-- Overload/Object/Machine.lean                                       -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Object.State

/-!
# The abstract machine

A program of the object model is a list of operations: definitions,
allocations, placement `new`, destructor calls, reads and writes through
pointers, `std::launder`, `std::start_lifetime_as`, `std::start_lifetime`,
`memcpy`, P4222R3's `now_init`, calls of the model's functions, and
block entry and exit. `step` runs one on a state and
produces a `Behavior`, `run` the list. There are no expressions beyond a
pointer variable and a constant: the fragment is the traces the lifetime
rules are about, not the language that produces them
(`decisions.md#object-fragment`).

Three rules give the machine its shape.

* **Creation reuses storage** ([basic.life]/2). Creating an object at an
  address ends the lifetime of every object whose storage it overlaps and
  that it is not nested within, with two exceptions: an array of
  `unsigned char` that provides storage for it ([intro.object]/3), and a
  subobject it corresponds to ([intro.object]/2), which makes the new
  object a subobject of the same containing object. If a replaced object
  was transparently replaceable by the new one, pointers to it follow
  ([basic.life]/9, /10); if not, they keep pointing to the dead object,
  and `std::launder` is how a pointer to the new one is obtained.
* **An access needs a live, type-accessible object** ([basic.life]/7,
  /8, [basic.lval]/11). Indirection through a pointer forms a glvalue;
  reading or writing through it is undefined if it refers to no object,
  to one outside its lifetime, or to one of a type the glvalue's type
  does not reach. Reading an indeterminate value is undefined and an
  erroneous one erroneous ([basic.indet]/2).
* **Some storage implicitly creates objects** ([intro.object]/13, /16).
  Storage from an allocation function, an array of `unsigned char` when
  its lifetime begins, and the destination of `memcpy` implicitly create
  the objects of implicit-lifetime type that give the program defined
  behaviour. The model creates them when they are first needed, at the
  first glvalue of their type formed at their address, provided no object
  created since the operation overlaps them
  (`decisions.md#implicit-creation`).
-/

namespace Overload.Object

namespace Machine

open State

/-- The integer type name of a scalar. -/
def scalarName (t : Ty) : String :=
  match t.stripConst with
  | .named n => n
  | _ => ""

/-- Is the type `unsigned char` or `std::byte`, the types whose
indeterminate and erroneous values propagate rather than misbehave
([basic.indet]/2)? -/
@[std rule "basic.indet#2"]
def isByteType (t : Ty) : Bool :=
  t.stripConst == .named "unsigned char" || t.stripConst == .named "std::byte"

/-- Create an object of type `ty` at an address, with its subobjects,
within `fuel` levels of nesting. A class's subobjects are created with
it: alive when the object is, except that a union's members are not
within their lifetime until one is initialized ([class.union.general]/2)
and, when `implicitOnly` is set, a subobject that is not of
implicit-lifetime type is created but its lifetime not started
([intro.object]/13). Returns the new state and the object's identity. -/
@[std rule "intro.object#2" "class.union.general#2" "intro.object#13"]
def createWithin (m : Model) : Nat → State → Ty → Nat → RegionId → Nat → Option ObjId → Bool → Bool → Life →
    Bool → State × ObjId
  | 0, s, ty, count, r, off, parent, isBase, um, life, _ =>
    let id := s.objects.length
    let ob : Obj := { ty, count, region := r, offset := off, size := count * m.sizeOf ty, life, parent,
                      isBase, unionMember := um }
    ({ s with objects := s.objects ++ [ob] }, id)
  | fuel + 1, s, ty, count, r, off, parent, isBase, um, life, implicitOnly =>
    let id := s.objects.length
    let ob : Obj := { ty, count, region := r, offset := off, size := count * m.sizeOf ty, life, parent,
                      isBase, unionMember := um }
    let s := { s with objects := s.objects ++ [ob] }
    if count != 1 then (s, id)
    else
      let bases := m.baseCount ty
      let union := m.isUnion ty
      let s := (m.layout ty).zipIdx.foldl (fun s ((e, o), i) =>
        let childLife :=
          if union then .notStarted
          else if implicitOnly && !m.implicitLifetime e then .notStarted
          else if life == .constructing then .notStarted
          else life
        (createWithin m fuel s e 1 r (off + o) (some id) (decide (i < bases)) union childLife implicitOnly).1) s
      (s, id)

/-- Create an object with its subobjects. -/
def create (m : Model) (s : State) (ty : Ty) (count : Nat) (r : RegionId) (off : Nat)
    (parent : Option ObjId) (life : Life) (implicitOnly : Bool := false) : State × ObjId :=
  createWithin m m.depth s ty count r off parent false false life implicitOnly

/-- The bytes of a region from an offset. -/
def bytesAt (s : State) (r : RegionId) (off n : Nat) : List Byte :=
  match s.region? r with
  | some rg => (rg.bytes.drop off).take n
  | none => []

/-- Replace the bytes of a region from an offset. A pointer value held
at an address the bytes overlap is lost: its object now has the bytes
written and no value beside them. -/
def writeBytes (s : State) (r : RegionId) (off : Nat) (bs : List Byte) : State :=
  s.updateRegion r fun rg =>
    { rg with bytes := rg.bytes.zipIdx.map fun (b, i) =>
        if off ≤ i && i < off + bs.length then bs[i - off]?.getD b else b
              held := rg.held.filter fun (h, _) => !State.overlaps h Model.pointerSize off bs.length }

/-- The pointer value held at an address, if one is. -/
def heldAt (s : State) (r : RegionId) (off : Nat) : Option Loc :=
  (s.region? r).bind fun rg => (rg.held.find? (·.1 == off)).map (·.2)

/-- Hold a pointer value at an address. The bytes there become
indeterminate: the value is not in them
(`decisions.md#pointer-members`). -/
def hold (s : State) (r : RegionId) (off : Nat) (l : Loc) : State :=
  let s := writeBytes s r off (List.replicate Model.pointerSize Byte.indeterminate)
  s.updateRegion r fun rg => { rg with held := (off, l) :: rg.held }

/-- Copy `n` bytes from one address to another, and with them every
pointer value held wholly within the source range. -/
def copyRange (s : State) (rs : RegionId) (offs : Nat) (rd : RegionId) (offd n : Nat) : State :=
  let carried : List (Nat × Loc) :=
    match s.region? rs with
    | some rg => rg.held.filter fun (h, _) => State.contains offs n h Model.pointerSize
    | none => []
  let s := writeBytes s rd offd (bytesAt s rs offs n)
  s.updateRegion rd fun rg => { rg with held := carried.map (fun (h, l) => (h - offs + offd, l)) ++ rg.held }

/-- Does the range lie within allocated storage of the region? -/
def allocated (s : State) (r : RegionId) (off n : Nat) : Bool :=
  match s.region? r with
  | some rg => !rg.released && off + n ≤ rg.bytes.length
  | none => false

/-- The children of an object, in declaration order. -/
def childrenOf (s : State) (o : ObjId) : List ObjId :=
  (s.objects.zipIdx.filter fun (ob, _) => ob.parent == some o).map (·.2)

/-- Begin the lifetime of an object and of its subobjects, every one;
for a union member, end the lifetime of the union's other members first,
since at most one is active ([class.union.general]/2). -/
@[std rule "class.union.general#2"]
def activate (s : State) (o : ObjId) : State :=
  let s :=
    match s.obj? o with
    | some { unionMember := true, parent := some u, .. } =>
      (childrenOf s u).foldl (fun (s : State) c => if c == o then s else s.endLifetime c) s
    | _ => s
  let members := o :: s.subobjectsOf o
  { s with objects := s.objects.zipIdx.map fun (x : Obj × Nat) =>
      if members.contains x.2 && x.1.life != Life.ended then { x.1 with life := .alive } else x.1 }

/-- Begin the lifetime of one object alone, as `std::start_lifetime`
does: no subobject has its lifetime started ([obj.lifetime]/2). For a
union member, the other members' lifetimes end. -/
@[std rule "obj.lifetime#2"]
def activateAlone (s : State) (o : ObjId) : State :=
  let s :=
    match s.obj? o with
    | some { unionMember := true, parent := some u, .. } =>
      (childrenOf s u).foldl (fun (s : State) c => if c == o then s else s.endLifetime c) s
    | _ => s
  s.updateObj o fun ob => { ob with life := .alive }

/-- Is some object overlapping the new one a const complete object of
static or automatic storage duration ([basic.life]/12)? -/
@[std rule "basic.life#12"]
def reuseConstComplete (m : Model) (s : State) (ty : Ty) (r : RegionId) (off : Nat) : Bool :=
  (s.objectsOverlapping r off (m.sizeOf ty)).any fun o =>
    (s.obj? o).any fun ob =>
      ob.isConst && ob.parent.isNone && (s.region? r).any (·.duration != .dynamic)

/-- The parent of an object created at an address: if the storage exactly
overlays a subobject `e` of an object within its lifetime, `e` not
potentially-overlapping and of the same type, the new object is a
subobject of `e`'s containing object ([intro.object]/2); otherwise it is
a complete object. -/
@[std rule "intro.object#2"]
def reuseParent (m : Model) (s : State) (ty : Ty) (r : RegionId) (off : Nat) : Option ObjId :=
  let n := m.sizeOf ty
  let corresponding := (s.objectsOverlapping r off n).find? fun e =>
    (s.obj? e).any fun eb =>
      eb.offset == off && eb.size == n && !eb.isBase && eb.ty.stripConst == ty.stripConst &&
        eb.count == 1 && eb.parent.isSome && eb.parent.any s.alive
  corresponding.bind fun e => (s.obj? e).bind (·.parent)

/-- Does an overlapped object survive the creation ([basic.life]/2)? The
containing object and its ancestors survive when the new object replaces
one of their subobjects, and a byte array providing storage survives
([intro.object]/3). -/
@[std rule "basic.life#2" "intro.object#3"]
def reuseKeeps (m : Model) (s : State) (ty : Ty) (r : RegionId) (off : Nat) (o : ObjId) : Bool :=
  let n := m.sizeOf ty
  (match reuseParent m s ty r off with
   | some p => o == p || s.nestedWithin p o
   | none => false) ||
    ((s.obj? o).any fun ob => ob.isByteArray && ob.life == .alive && contains ob.offset ob.size off n)

/-- The state after the creation has reused the storage: the lifetime of
every overlapped object that does not survive has ended. -/
@[std rule "basic.life#2"]
def reuseState (m : Model) (s : State) (ty : Ty) (r : RegionId) (off : Nat) : State :=
  (s.objectsOverlapping r off (m.sizeOf ty)).foldl
    (fun s o => if reuseKeeps m s ty r off o then s else s.endLifetime o) s

/-- Storage reuse ([basic.life]/2): an object of type `ty` is about to be
created at an address. Creating it within the storage of a const
complete object of static or automatic storage duration is undefined
([basic.life]/12); otherwise the lifetime of every overlapped object the
new object is not nested within ends, except an array that provides
storage for it, and the new object has the parent `reuseParent` gives.
Returns the state and the parent, if any. -/
@[std rule "basic.life#2" "basic.life#12" "intro.object#2" "intro.object#3"]
def reuse (m : Model) (s : State) (ty : Ty) (r : RegionId) (off : Nat) : Behavior (State × Option ObjId) :=
  if reuseConstComplete m s ty r off then .undefined .constStorageReuse
  else .defined (reuseState m s ty r off, reuseParent m s ty r off)

/-- Can an object of type `ty` be taken as implicitly created at an
address ([intro.object]/13, /16): the range lies in one an operation
implicitly created objects in, the type is an implicit-lifetime type, no
object created since that operation overlaps the range, and every object
from before it that overlaps the range is either a byte array providing
storage for it or one the operation could have ended the lifetime of by
reusing its storage: not const, and not used since the operation
(`decisions.md#implicit-creation`)? -/
@[std rule "intro.object#13" "intro.object#16"]
def implicitlyCreatable (m : Model) (s : State) (ty : Ty) (r : RegionId) (off : Nat) : Bool :=
  let n := m.sizeOf ty
  m.implicitLifetime ty && allocated s r off n &&
    match s.region? r with
    | some rg =>
      rg.implicit.any fun ir =>
        contains ir.offset ir.size off n &&
          (s.objectsOverlapping r off n).all fun o =>
            if o ≥ ir.epochObjects then false
            else (s.obj? o).any fun ob =>
              (ob.isByteArray && ob.life == .alive && contains ob.offset ob.size off n) ||
              (ob.lastUse < ir.epochClock && !ob.isConst)
    | none => false

/-- The object of type `ty` within its lifetime at an address, found or
implicitly created: what a pointer to a suitable created object points
to ([intro.object]/14). Implicit creation reuses the storage like any
creation ([basic.life]/2). -/
@[std rule "intro.object#14"]
def pointAt (m : Model) (s : State) (ty : Ty) (r : RegionId) (off : Nat) : State × Option ObjId :=
  match s.liveObjectAt ty r off with
  | some o => (s, some o)
  | none =>
    if implicitlyCreatable m s ty r off then
      match reuse m s ty r off with
      | .defined (s, parent) =>
        let (s, o) := create m s ty 1 r off parent .alive true
        (s, some o)
      | _ => (s, none)
    else (s, none)

/-- Indirection: the object a pointer's glvalue denotes ([expr.unary.op]/1).
A pointer to an object denotes that object, or the one that transparently
replaced it ([basic.life]/10), within its lifetime or not; a pointer into
storage denotes the object of the pointer's type found or implicitly
created there, and refers to no object otherwise ([basic.life]/7); the
null and invalid pointer values point to nothing ([basic.compound]/6). -/
@[std rule "expr.unary.op#1" "basic.life#7" "basic.compound#6"]
def deref (m : Model) (s : State) (p : Ptr) : Behavior (State × ObjId) :=
  match p.loc with
  | .object o => let o := s.resolve o; .defined (s.touch o, o)
  | .storage r off =>
    if !allocated s r off 0 then .undefined .invalidPointer
    else
      match pointAt m s p.ty r off with
      | (s, some o) => .defined (s.touch o, o)
      | (_, none) => .undefined .noObject
  | .null => .undefined .nullPointer
  | .invalid => .undefined .invalidPointer

/-- Destruction through a pointer: `p->~T()` ([class.dtor]/16, /18). The
destructor's class must be the object's, and invoking it for an object
whose lifetime has ended is undefined; otherwise the object's lifetime
ends and so does that of everything nested within it ([basic.life]/2). -/
@[std rule "class.dtor#16" "class.dtor#18" "basic.life#2"]
def destroyThrough (m : Model) (s : State) (p : Ptr) : Behavior State := do
  let (s, o) ← deref m s p
  match s.obj? o with
  | none => .undefined .noObject
  | some ob =>
    if ob.ty.stripConst != p.ty.stripConst then .undefined .wrongDestructor
    else if ob.life != .alive then .undefined .destructorOutsideLifetime
    else .defined (s.endLifetime o)

/-- The union member whose lifetime an assignment through the glvalue
denoting `o` begins ([class.union.general]/5): the outermost object on
the parent chain from `o` that is not within its lifetime, when that
object is a member of a union within its lifetime and every type on the
chain has a trivial default constructor that is not deleted. -/
@[std rule "class.union.general#5"]
def unionActivation (m : Model) (s : State) (o : ObjId) : Option ObjId :=
  let rec go : Nat → ObjId → Option ObjId
    | 0, _ => none
    | fuel + 1, o =>
      match s.obj? o with
      | some ob =>
        if ob.life == .alive || !m.trivialDefaultCtor ob.ty then none
        else if ob.unionMember then
          match ob.parent with
          | some u => if s.alive u then some o else none
          | none => none
        else
          match ob.parent with
          | some p => go fuel p
          | none => none
      | none => none
  go s.objects.length o

/-- The lvalue-to-rvalue conversion through a pointer ([conv.lval]). The
glvalue must denote an object within its lifetime ([basic.life]/8) that
is type-accessible through the glvalue's type ([basic.lval]/11); the
value is decoded from the object representation, and an indeterminate
value is undefined behaviour, an erroneous one erroneous behaviour,
unless the type is `unsigned char` or `std::byte` ([basic.indet]/2). -/
@[std rule "basic.life#8" "basic.lval#11" "basic.indet#2" "conv.lval#3"]
def readThrough (m : Model) (s : State) (p : Ptr) : Behavior (State × Value) := do
  let (s, o) ← deref m s p
  match s.obj? o with
  | none => .undefined .noObject
  | some ob =>
    if ob.life != .alive then .undefined (if ob.unionMember then .inactiveMember else .outsideLifetime)
    else if !typeAccessible p.ty ob.ty then .undefined .typeInaccessible
    else if !Model.isScalar p.ty then .illFormed .notScalar
    else
      let n := scalarName p.ty
      match decode n (bytesAt s ob.region ob.offset (integerSize n)) with
      | none => .undefined .invalidRepresentation
      | some .indeterminate =>
        if isByteType p.ty then .defined (s, .indeterminate) else .undefined .indeterminateValue
      | some .erroneous =>
        if isByteType p.ty then .defined (s, .erroneous)
        else .erroneous ({ s with errors := s.errors ++ [.erroneousValue] }, .erroneous) .erroneousValue
      | some v => .defined (s, v)

/-- The tail of an assignment, once the object is within its lifetime:
the object must be type-accessible ([basic.lval]/11) and not const
([dcl.type.cv]/4), and the fragment assigns scalars alone. -/
@[std rule "basic.lval#11" "dcl.type.cv#4"]
def writeTail (m : Model) (s : State) (p : Ptr) (o : ObjId) (ob : Obj) (v : Int) : Behavior State :=
  if !typeAccessible p.ty ob.ty then .undefined .typeInaccessible
  else if ob.isConst || (s.obj? (s.completeObject o)).any Obj.isConst then .undefined .modifiesConst
  else if !Model.isScalar p.ty then .illFormed .notScalar
  else
    let n := scalarName p.ty
    .defined (writeBytes s ob.region ob.offset (encode v (integerSize n)))

/-- Assignment through a pointer ([expr.assign]). Modifying through a
const glvalue is ill-formed ([basic.lval]/10); the glvalue must denote an
object within its lifetime, except that an assignment to a union member
of scalar or trivially default-constructible class type begins its
lifetime ([class.union.general]/5); then `writeTail`. -/
@[std rule "basic.lval#10" "basic.life#8" "class.union.general#5"]
def writeThrough (m : Model) (s : State) (p : Ptr) (v : Int) : Behavior State := do
  if p.ty.isConst then .illFormed .constGlvalue
  else
    let (s, o) ← deref m s p
    match s.obj? o with
    | none => .undefined .noObject
    | some ob =>
      let s ←
        if ob.life == .alive then pure s
        else
          match unionActivation m s o with
          | some u => pure (activate s u)
          | none => .undefined (if ob.unionMember then .inactiveMember else .outsideLifetime)
      writeTail m s p o ob v

/-- The lvalue-to-rvalue conversion of an object of pointer type
([conv.lval]). The glvalue must denote an object within its lifetime
([basic.life]/8) of the glvalue's type. The value is the one held beside
the bytes; with none held, the bytes decide: zero-initialized bytes are
the null pointer value, an indeterminate one is undefined and an
erroneous one erroneous behaviour ([basic.indet]/2), and bytes written
any other way are not a pointer the model can read. -/
@[std rule "conv.lval#3" "basic.life#8" "basic.indet#2" "basic.compound#3"]
def loadThrough (m : Model) (s : State) (p : Ptr) : Behavior (State × Loc) := do
  let (s, o) ← deref m s p
  match s.obj? o with
  | none => .undefined .noObject
  | some ob =>
    if ob.life != .alive then .undefined (if ob.unionMember then .inactiveMember else .outsideLifetime)
    else if !(Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) then .undefined .typeInaccessible
    else
      match heldAt s ob.region ob.offset with
      | some l => .defined (s, l)
      | none =>
        let bs := bytesAt s ob.region ob.offset Model.pointerSize
        if bs.all (· == Byte.zero) then .defined (s, .null)
        else if bs.any (· == Byte.indeterminate) then .undefined .indeterminateValue
        else if bs.any (· == Byte.erroneous) then
          .erroneous ({ s with errors := s.errors ++ [.erroneousValue] }, .invalid) .erroneousValue
        else .undefined .invalidRepresentation

/-- Assignment to an object of pointer type through a pointer to it
([expr.assign]): not through a const glvalue ([basic.lval]/10), to an
object within its lifetime ([basic.life]/8) that is not const
([dcl.type.cv]/4). -/
@[std rule "basic.lval#10" "basic.life#8" "dcl.type.cv#4"]
def storeThrough (m : Model) (s : State) (p : Ptr) (l : Loc) : Behavior State := do
  if p.ty.isConst then .illFormed .constGlvalue
  else
    let (s, o) ← deref m s p
    match s.obj? o with
    | none => .undefined .noObject
    | some ob =>
      if ob.life != .alive then .undefined (if ob.unionMember then .inactiveMember else .outsideLifetime)
      else if !(Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) then .undefined .typeInaccessible
      else if ob.isConst || (s.obj? (s.completeObject o)).any Obj.isConst then .undefined .modifiesConst
      else .defined (hold s ob.region ob.offset l)

/-- `*dst = *src;` for two objects of one type. A scalar or a pointer is
copied. A class is copied by its copy assignment operator, which when
implicitly defined copies its subobjects memberwise
([class.copy.assign]/12): the bytes, and the pointer values held within
them. A class whose copy assignment operator is deleted cannot be
assigned ([class.copy.assign]/7). Both objects must be within their
lifetimes, and the destination not const. -/
@[std rule "class.copy.assign#12" "class.copy.assign#7" "basic.life#8" "dcl.type.cv#4"]
def assignThrough (m : Model) (s : State) (pd ps : Ptr) : Behavior State := do
  if pd.ty.isConst then .illFormed .constGlvalue
  else
    let (s, od) ← deref m s pd
    let (s, os) ← deref m s ps
    match s.obj? od, s.obj? os with
    | some d, some c =>
      if d.life != .alive || c.life != .alive then .undefined .outsideLifetime
      else if d.ty.stripConst != c.ty.stripConst || pd.ty.stripConst != d.ty.stripConst then
        .undefined .typeInaccessible
      else if m.isClass d.ty && m.program.isDeleted d.ty.stripConst .copyAssign then .illFormed .notAssignable
      else if d.isConst || (s.obj? (s.completeObject od)).any Obj.isConst then .undefined .modifiesConst
      else .defined (copyRange s c.region c.offset d.region d.offset d.size)
    | _, _ => .undefined .noObject

/-- Link every ended object the new object transparently replaces to it
([basic.life]/10). -/
@[std rule "basic.life#10"]
def linkReplacements (s : State) (new : ObjId) : State :=
  (s.overlappingWith new).foldl (fun s o =>
    if (s.obj? o).any (·.life == .ended) && (s.obj? o).any (·.replacedBy.isNone) &&
        s.transparentlyReplaceable o new then
      s.updateObj o fun ob => { ob with replacedBy := some new }
    else s) s

/-- Zero-initialize an object's storage: its scalar leaves' bytes are
zero, padding bits zero, and for a union its first member's
([dcl.init.general]/5). -/
@[std rule "dcl.init.general#5"]
def zeroInit (m : Model) (s : State) (ty : Ty) (r : RegionId) (off : Nat) : State :=
  writeBytes s r off (List.replicate (m.sizeOf ty) Byte.zero)

/-- Default-initialization of an object just created ([dcl.init.general]/6):
a class's default constructor is called, which for a user-provided one
does what `ctorInits` says and for a trivial one nothing, so that the
initialization is vacuous ([basic.life]/2); a default member initializer
gives its member zero; a scalar is not initialized. A class whose default
constructor is deleted or absent cannot be default-initialized. -/
@[std rule "dcl.init.general#6" "basic.life#2"]
def defaultInit (m : Model) (s : State) (o : ObjId) (ty : Ty) (r : RegionId) (off : Nat) : Behavior State :=
  if Model.isScalar ty || Model.isPointer ty || m.isUnion ty then .defined s
  else if !m.hasDefaultCtor ty then .illFormed .noDefaultConstructor
  else
    let lay := m.layout ty
    let bases := m.baseCount ty
    -- Default member initializers, then the constructor's own writes.
    let s := (lay.zipIdx.foldl (fun s ((e, eo), i) =>
      if i ≥ bases && ((m.membersOf ty)[i - bases]?.any (·.init)) then zeroInit m s e r (off + eo) else s) s)
    let s := (m.ctorInitsOf ty).foldl (fun s (i, v) =>
      match lay[i]? with
      | some (e, eo) => if Model.isScalar e then writeBytes s r (off + eo) (encode v (integerSize (scalarName e))) else s
      | none => s) s
    let _ := o
    .defined s

/-- Apply an initializer to an object just created at an address. -/
@[std rule "dcl.init.general#8" "dcl.init.general#15" "dcl.init.aggr#4" "dcl.init.aggr#6"]
def applyInit (m : Model) (s : State) (o : ObjId) (ty : Ty) (r : RegionId) (off : Nat) :
    Init → Behavior State
  | .default => defaultInit m s o ty r off
  | .value =>
    let s := if m.userProvidedDefaultCtor ty then s else zeroInit m s ty r off
    let s := if m.isUnion ty then (match childrenOf s o with | c :: _ => activate s c | [] => s) else s
    defaultInit m s o ty r off
  | .scalar v =>
    if Model.isScalar ty then .defined (writeBytes s r off (encode v (integerSize (scalarName ty))))
    else .illFormed .notScalar
  | .braces vs =>
    if Model.isScalar ty then
      match vs with
      | [v] => .defined (writeBytes s r off (encode v (integerSize (scalarName ty))))
      | [] => .defined (zeroInit m s ty r off)
      | _ => .illFormed .notAggregate
    else if !m.aggregate ty then .illFormed .notAggregate
    else
      let s := if m.isUnion ty then (match childrenOf s o with | c :: _ => activate s c | [] => s) else s
      let leaves := m.leaves ty
      if vs.length > leaves.length then .illFormed .notAggregate
      else
        .defined (leaves.zipIdx.foldl (fun s ((e, eo), i) =>
          let v := vs[i]?.getD 0
          writeBytes s r (off + eo) (encode v (integerSize (scalarName e)))) s)

/-- Whether creating an object of this type with this initializer leaves
it under construction: a class with a constructor body and a default or
value initializer. -/
def underConstruction (m : Model) (ty : Ty) (init : Init) (count : Nat) : Bool :=
  count == 1 && (m.ctorOf? ty).isSome && (init == .default || init == .value)

/-- The state after a byte array's creation: its lifetime beginning
implicitly creates objects within it ([intro.object]/16), and
value-initialization zeroes it. -/
@[std rule "intro.object#16" "dcl.init.general#8"]
def byteBufferState (m : Model) (s : State) (ty : Ty) (r : RegionId) (off : Nat) (init : Init) (count : Nat)
    (o : ObjId) : State :=
  let s := s.updateRegion r fun rg =>
    { rg with implicit := rg.implicit ++ [{ offset := off, size := count * m.sizeOf ty, epochObjects := o + 1, epochClock := s.clock }] }
  if init == .default then s else writeBytes s r off (List.replicate (count * m.sizeOf ty) Byte.zero)

/-- Creation once the storage has been reused: the object is made with its
subobjects, under construction or alive, the ended objects it
transparently replaces are linked to it ([basic.life]/10), and it is
initialized unless it is under construction (`construct` does that) or a
byte array, whose lifetime beginning implicitly creates objects within it
([intro.object]/16). -/
@[std rule "basic.life#10" "intro.object#16" "dcl.init.general#8"]
def createAfter (m : Model) (s : State) (ty : Ty) (r : RegionId) (off : Nat) (init : Init) (count : Nat)
    (parent : Option ObjId) : Behavior (State × ObjId) :=
  let (s, o) := create m s ty count r off parent (if underConstruction m ty init count then .constructing else .alive)
  let s := linkReplacements s o
  if underConstruction m ty init count then .defined (s, o)
  else if count != 1 then .defined (byteBufferState m s ty r off init count o, o)
  else
    applyInit m s o ty r off init >>= fun s => .defined (s, o)

/-- Create an object of type `ty` with an initializer in storage already
obtained, reusing the storage: the general step behind a definition, a
`new` and a placement `new`. The storage must be allocated, large enough
for the object ([obj.lifetime]/4 for the library's precondition, the
allocation function's guarantee for `new`). -/
@[std rule "basic.life#2"]
def createObject (m : Model) (s : State) (ty : Ty) (r : RegionId) (off : Nat) (init : Init)
    (count : Nat := 1) : Behavior (State × ObjId) :=
  if !allocated s r off (count * m.sizeOf ty) then .undefined .lifetimePrecondition
  else reuse m s ty r off >>= fun (s, parent) => createAfter m s ty r off init count parent

/-- A new region of storage. -/
def obtain (s : State) (d : Duration) (bytes : List Byte) (implicit : Bool) : State × RegionId :=
  let r := s.regions.length
  let rg : Region :=
    { duration := d, bytes
      implicit := if implicit then [{ offset := 0, size := bytes.length, epochObjects := s.objects.length, epochClock := s.clock }] else [] }
  ({ s with regions := s.regions ++ [rg] }, r)

/-- Release a region: its duration ends, the lifetime of every object in
it ends ([basic.life]/2), and every pointer into it becomes invalid
([basic.compound]/3, /6). -/
@[std rule "basic.stc.dynamic.deallocation#5" "basic.life#2" "basic.compound#6"]
def release (s : State) (r : RegionId) : State :=
  let s := s.updateRegion r fun rg => { rg with released := true }
  let s := { s with objects := s.objects.map fun (ob : Obj) =>
    if ob.region == r && ob.life == Life.alive then { ob with life := .ended } else ob }
  let invalidate (xp : String × Ptr) : String × Ptr :=
    match s.locAddress xp.2.loc with
    | some (r', _) => if r' == r then (xp.1, { xp.2 with loc := .invalid }) else xp
    | none => xp
  let s := { s with ptrs := s.ptrs.map invalidate }
  -- A reference into the region refers to nothing now. It is not
  -- rebound: nothing can rebind it ([dcl.init.ref]/2).
  let gone (l : Loc) : Loc :=
    match s.locAddress l with
    | some (r', _) => if r' == r then .invalid else l
    | none => l
  let s := { s with refs := s.refs.map (fun (b : NamedRef) => { b with loc := gone b.loc }),
                    memberRefs := s.memberRefs.map (fun (b : MemberRef) => { b with loc := gone b.loc }) }
  -- The pointer values objects hold are invalidated the same way.
  { s with regions := s.regions.map fun (rg : Region) =>
      if rg.held.isEmpty then rg
      else { rg with held := rg.held.map fun (h, l) =>
        match s.locAddress l with
        | some (r', _) => if r' == r then (h, Loc.invalid) else (h, l)
        | none => (h, l) } }

/-- The caller's pointer variables as a body leaves them: a pointer
into storage the body released is invalid on return, as it would have
been had the caller released it ([basic.stc.general]/4). -/
@[std rule "basic.stc.general#4" "basic.compound#6"]
def afterBody (s : State) (ptrs : List (String × Ptr)) : List (String × Ptr) :=
  ptrs.map fun (x, p) =>
    match s.locAddress p.loc with
    | some (r, _) => if (s.region? r).any (·.released) then (x, { p with loc := .invalid }) else (x, p)
    | none => (x, p)

/-- The region and offset of a pointer's address, or the undefined
behaviour of using a pointer that represents none. -/
def addressOf (s : State) (p : Ptr) (why : Why) : Behavior (RegionId × Nat) :=
  match s.locAddress p.loc with
  | some a => .defined a
  | none => .undefined why

/-- Look a pointer variable up. -/
def ptr (s : State) (x : String) : Behavior Ptr :=
  match s.ptr? x with
  | some p => .defined p
  | none => .illFormed (.unbound x)

/-- Record an automatic object in the innermost block. -/
def inBlock (s : State) (o : ObjId) : State :=
  match s.blocks with
  | b :: bs => { s with blocks := (b ++ [o]) :: bs }
  | [] => s

/-- A member of reference type read through a pointer to its holder
([expr.ref]/8): an lvalue of the type referred to, designating what the
member is bound to, whatever the holder's value category and const. The
holder must be within its lifetime or under construction or destruction
([basic.life]/7, [class.cdtor]/1). -/
@[std rule "expr.ref#8" "basic.life#7" "class.cdtor#1"]
def refMemberThrough (m : Model) (s : State) (p : Ptr) (name : String) (holder : Cat) :
    Behavior (State × Ptr × Cat) := do
  let (s, o) ← deref m s p
  match s.obj? o with
  | none => .undefined .noObject
  | some ob =>
    if ob.ty.stripConst != p.ty.stripConst then .undefined .typeInaccessible
    else if ob.life != .alive && ob.life != .constructing && ob.life != .destructing then
      .undefined .outsideLifetime
    else
      match s.memberRef? o name with
      | none => .illFormed (.unbound name)
      | some b =>
        let s := if holder == .lvalue then s else s.note .referenceMemberIsLvalue
        .defined (s, { ty := Reference.memberAccessType p.ty.isConst b.ty, loc := b.loc },
          Reference.memberAccess holder b.ty)

/-- Materialize a prvalue as a temporary object ([conv.rval]/1,
[class.temporary]/1): an object in storage of its own, recorded among
the temporaries of the full-expression. -/
@[std rule "conv.rval#1" "class.temporary#1"]
def materialize (m : Model) (s : State) (ty : Ty) (init : Init) : Behavior (State × ObjId) :=
  if (m.ctorOf? ty).isSome then .illFormed .outsideFragment
  else if m.leavesReference ty init then .illFormed .referenceUninitialized
  else
    let (s, r) := obtain s .automatic (List.replicate (m.sizeOf ty) Byte.erroneous) false
    createObject m s ty r 0 init >>= fun (s, o) => .defined ({ s with temps := s.temps ++ [o] }, o)

/-- The value read for a reference to a scalar of another type, converted
and materialized: the reference binds to the temporary and not to the
object read ([dcl.init.ref]/5). A value that is not an integer cannot
be converted. -/
@[std rule "dcl.init.ref#5" "conv.rval#1"]
def convertedValue (m : Model) (ty : Ty) : State × Value → Behavior (State × Ptr × Cat × Option ObjId)
  | (s, .int n) =>
    materialize m s ty (.scalar n) >>= fun (s, o) =>
      .defined (s.note .convertedTemporary, { ty, loc := .object o }, .xvalue, some o)
  | _ => .undefined .indeterminateValue

/-- The glvalue of `*p` converted to a scalar of another type
([dcl.init.ref]/5): the scalar is read, and `convertedValue`. -/
@[std rule "dcl.init.ref#5"]
def convertedGlvalue (m : Model) (s : State) (ty : Ty) (p : Ptr) : Behavior (State × Ptr × Cat × Option ObjId) :=
  if !Model.isScalar ty || !Model.isScalar p.ty || p.ty.stripConst == ty.stripConst then .illFormed .cannotBind
  else readThrough m s p >>= convertedValue m ty

/-- The element `i` of the object a class glvalue designates
([expr.ref]/8), a temporary expression when the glvalue is one
([class.temporary]/6). The object must be within its lifetime or under
construction or destruction ([basic.life]/7, [class.cdtor]/1). -/
@[std rule "expr.ref#8" "class.temporary#6" "basic.life#7" "class.cdtor#1"]
def subobjectGlvalue (m : Model) (i : Nat) :
    State × Ptr × Cat × Option ObjId → Behavior (State × Ptr × Cat × Option ObjId)
  | (s, p, c, origin) =>
    deref m s p >>= fun (s, o) =>
      match s.obj? o with
      | none => .undefined .noObject
      | some ob =>
        if ob.ty.stripConst != p.ty.stripConst then .undefined .typeInaccessible
        else if ob.life != .alive && ob.life != .constructing && ob.life != .destructing then
          .undefined .outsideLifetime
        else
          match (childrenOf s o)[i]? with
          | none => .illFormed (.unbound "member")
          | some k =>
            match s.obj? k with
            | none => .undefined .noObject
            | some kb =>
              .defined (s, { ty := Reference.memberAccessType p.ty.isConst kb.ty, loc := .object k },
                Reference.memberAccess c kb.ty, origin)

/-- The direct base class `i` of the object a class glvalue designates,
reached by a derived-to-base conversion: the base subobject, a
temporary expression when the glvalue is one ([class.temporary]/6). The
bases are the leading elements. -/
@[std rule "dcl.init.ref#5" "class.temporary#6"]
def baseGlvalue (m : Model) (i : Nat) (g : State × Ptr × Cat × Option ObjId) :
    Behavior (State × Ptr × Cat × Option ObjId) :=
  if i < m.baseCount g.2.1.ty then subobjectGlvalue m i g else .illFormed (.unbound "base")

/-- `static_cast<T>(e)` for a reference type `T`, the glvalue of `e`
given: a cast without a user-defined conversion, so `T` must bind `e`
directly. The result designates what `e` does, an lvalue for an lvalue
reference and an xvalue for an rvalue reference ([expr.static.cast]/1,
/5), and is a temporary expression when `e` is one
([class.temporary]/6). -/
@[std rule "expr.static.cast#1" "expr.static.cast#5" "class.temporary#6"]
def castGlvalue (ty : Ty) : State × Ptr × Cat × Option ObjId → Behavior (State × Ptr × Cat × Option ObjId)
  | (s, p, c, origin) =>
    if !Reference.bindsDirectly ty c p.ty then .illFormed .cannotBind
    else .defined (s, { p with ty := ty.referred }, Reference.castCategory ty, origin)

/-- A temporary and the temporaries its reference members hold, and
theirs, to `fuel` levels. -/
def heldTemporaries (s : State) : Nat → ObjId → List ObjId
  | 0, t => [t]
  | fuel + 1, t =>
    t :: (s.memberRefs.filterMap fun b => if b.holder == t then b.temporary else none).flatMap
      (heldTemporaries s fuel)

/-- Extend a temporary to the lifetime of a reference of the innermost
block ([class.temporary]/6): it leaves the full-expression's
temporaries and joins the block, and with it, recursively, every
temporary bound to one of its reference members (the note to
[class.temporary]/6), in their order of creation. A temporary holds
only temporaries created before it, so the number of objects bounds
the recursion. -/
@[std rule "class.temporary#6"]
def extendTemporary (s : State) (t : ObjId) : State :=
  let held := heldTemporaries s s.objects.length t
  let temps := s.temps.filter (!held.contains ·)
  match s.blocks with
  | b :: bs => { s with temps, blocks := (b ++ s.temps.filter held.contains) :: bs }
  | [] => { s with temps }

/-- Bind a reference of the collapsed type `ty'` to the glvalue of its
initializer at a site, the tail of `bindRef`: directly, to an object
type-accessible through the glvalue ([dcl.init.ref]/5, [dcl.ref]/6);
when the glvalue is a temporary expression, the site decides
([class.temporary]/6): extended, left with the temporary holding the
reference, left to the full-expression, or ill-formed. -/
@[std rule "dcl.init.ref#5" "dcl.ref#6" "class.temporary#6"]
def bindGlvalue (m : Model) (ty' : Ty) (site : Site) :
    State × Ptr × Cat × Option ObjId → Behavior (State × Ty × Loc)
  | (s, p, c, origin) =>
    if !Reference.bindsDirectly ty' c p.ty then .illFormed .cannotBind
    else
      deref m s p >>= fun (s, o) =>
        match s.obj? o with
        | none => .undefined .noObject
        | some ob =>
          if !typeAccessible p.ty ob.ty then .undefined .typeInaccessible
          else
            match origin, site.fate with
            | none, _ => .defined (s, ty', .object o)
            | some t, .extended => .defined (extendTemporary (s.note .lifetimeExtension) t, ty', .object o)
            | some _, .withHolder => .defined (s, ty', .object o)
            | some _, .fullExpression sp => .defined (s.note sp, ty', .object o)
            | some _, .illFormed sp => .illFormed (.bindsTemporary sp)

/-- The member of reference type of an aggregate that has one and no
element holding another, named `name`: the aggregates whose
temporaries `RefInit.aggregate` makes. -/
def aggregateMember? (m : Model) (ty : Ty) (name : String) : Option Member :=
  match m.refMembers ty with
  | [mem] => if mem.name == name && !(m.elements ty).any m.holdsReference then some mem else none
  | _ => none

/-- The temporary aggregate `T{init}` after its member of reference type
is bound: the object is created in storage of its own and recorded
among the temporaries of the full-expression, and its member is bound,
holding the temporary `origin` it was bound to, if any. -/
@[std rule "dcl.init.aggr#5" "conv.rval#1" "class.temporary#1"]
def holdMember (m : Model) (ty : Ty) (name : String) (origin : Option ObjId) :
    State × Ty × Loc → Behavior (State × Ptr × Cat × Option ObjId)
  | (s, rty, loc) =>
    let (s, r) := obtain s .automatic (List.replicate (m.sizeOf ty) Byte.erroneous) false
    createObject m s ty r 0 (.braces []) 1 >>= fun (s, o) =>
      .defined ({ s with temps := s.temps ++ [o],
                         memberRefs := s.memberRefs ++ [{ holder := o, name, ty := rty, loc, temporary := origin }] },
        { ty, loc := .object o }, .xvalue, some o)

/-- The temporary aggregate `T{init}`, the glvalue of `init` given: its
member is bound at `Site.temporaryAggregate`, so that a temporary it
binds stays with the aggregate, and the aggregate is materialized
([dcl.init.aggr]/5, [conv.rval]/1). The result is a temporary
expression. -/
@[std rule "dcl.init.aggr#5" "conv.rval#1" "class.temporary#6"]
def temporaryAggregate (m : Model) (ty : Ty) (mem : Member) (g : State × Ptr × Cat × Option ObjId) :
    Behavior (State × Ptr × Cat × Option ObjId) :=
  bindGlvalue m mem.ty .temporaryAggregate g >>= holdMember m ty mem.name g.2.2.2

/-- The glvalue a reference initializer denotes: a pointer to what it
designates, its value category, and the temporary object it was
obtained through, if it is a temporary expression in the sense of
[class.temporary]/6. A name of rvalue reference type is an lvalue
([expr.prim.id.unqual]/12), and the run notes that it relied on it. A
prvalue is materialized ([conv.rval]/1); an lvalue of another scalar
type is converted and the result materialized, so that the glvalue
denotes a copy ([dcl.init.ref]/5). A subobject, a base and a cast of a
temporary expression are temporary expressions ([class.temporary]/6),
and so is a temporary aggregate. -/
@[std rule "expr.prim.id.unqual#12" "expr.type#1" "forward#10" "conv.rval#1" "dcl.init.ref#5" "class.temporary#6"]
def glvalue (m : Model) (s : State) : RefInit → Behavior (State × Ptr × Cat × Option ObjId)
  | .lvalue p => ptr s p >>= fun p => .defined (s, p, .lvalue, none)
  | .xvalue p => ptr s p >>= fun p => .defined (s, p, .xvalue, none)
  | .name r =>
    match s.ref? r with
    | none => .illFormed (.unbound r)
    | some b =>
      let s := match b.ty with | .rref _ => s.note .namedRvalueIsLvalue | _ => s
      .defined (s, { ty := b.ty.referred, loc := b.loc }, Reference.idExpression false, none)
  | .member p name holder =>
    ptr s p >>= fun p => refMemberThrough m s p name holder >>= fun (s, p, c) => .defined (s, p, c, none)
  | .prvalue ty init =>
    materialize m s ty init >>= fun (s, o) => .defined (s, { ty, loc := .object o }, .xvalue, some o)
  | .converted p ty => ptr s p >>= convertedGlvalue m s ty
  | .sub e i => glvalue m s e >>= subobjectGlvalue m i
  | .base e i => glvalue m s e >>= baseGlvalue m i
  | .cast e ty => glvalue m s e >>= castGlvalue ty
  | .aggregate ty name e =>
    if !m.aggregate ty then .illFormed .notAggregate
    else
      match aggregateMember? m ty name with
      | none => .illFormed .referenceUninitialized
      | some mem => glvalue m s e >>= temporaryAggregate m ty mem

/-- Bind a reference of type `ty` to an initializer at a site
([dcl.init.ref]/5): directly, to the object the glvalue designates. A
declared type that is a reference to a reference collapses first
([dcl.ref]/7). The glvalue must designate an object, so not through a
null or invalid pointer ([expr.unary.op]/1), and one that is
type-accessible through it ([dcl.ref]/6); the object may be outside its
lifetime. When the glvalue is a temporary expression the site decides
([class.temporary]/6): the temporary is extended to the lifetime of the
reference, here by joining the innermost block; or it is left to its
full-expression; or the binding is ill-formed. The result is the
collapsed type and the object bound. -/
@[std rule "dcl.init.ref#5" "dcl.ref#7" "dcl.ref#6" "class.temporary#6"]
def bindRef (m : Model) (s : State) (ty : Ty) (init : RefInit) (site : Site := .variable) :
    Behavior (State × Ty × Loc) :=
  let ty' := ty.collapse
  let s := if ty' == ty then s else s.note .collapsing
  if !ty'.isRef then .illFormed .referenceUninitialized
  else glvalue m s init >>= bindGlvalue m ty' site

/-- Bind the reference members of an aggregate to their initializers,
by name and in declaration order ([dcl.init.aggr]/5, /6): every one of
them, and no reference nested in an element, which the initializer list
of the model cannot reach. -/
@[std rule "dcl.init.aggr#5" "dcl.init.aggr#6"]
def bindMembers (m : Model) (s : State) (ty : Ty) (inits : List (String × RefInit)) (site : Site) :
    Behavior (State × List (String × Ty × Loc)) :=
  if !m.aggregate ty then .illFormed .notAggregate
  else if (m.refMembers ty).map (·.name) != inits.map (·.1) || (m.elements ty).any m.holdsReference then
    .illFormed .referenceUninitialized
  else
    ((m.refMembers ty).zip inits).foldl (fun acc (mem, _, init) =>
      acc >>= fun (s, l) =>
        bindRef m s mem.ty init site >>= fun (s, ty, loc) => .defined (s, l ++ [(mem.name, ty, loc)]))
      (.defined (s, []))

/-- Block exit with no destructor body to run: the block's references
end, its automatic objects are destroyed in reverse order of creation
([class.dtor]/14), and their storage is released ([basic.stc.auto]/1). -/
@[std rule "class.dtor#14" "basic.life#11" "basic.stc.auto#1"]
def endBlockPlain (m : Model) (s : State) : Behavior State :=
  match s.blocks with
  | [] => .illFormed .noBlock
  | b :: bs =>
    let s := { s.endRefs with blocks := bs }
    let destroyed : Behavior State := b.reverse.foldl (fun acc o =>
      acc >>= fun s =>
        match s.obj? o with
        | some ob =>
          if !m.nontrivialDtor ob.ty then .defined s
          else if ob.life == .alive then .defined (s.endLifetime o)
          else
            match s.liveObjectAt ob.ty ob.region ob.offset with
            | some o' => .defined (s.endLifetime o')
            | none => .undefined .implicitDestructor
        | none => .defined s) (.defined s)
    destroyed >>= fun s =>
      .defined (b.foldl (fun s o =>
        match s.obj? o with
        | some ob => release s ob.region
        | none => s) s)

/-- The end of a full-expression as a block exit: the temporaries not
extended are the objects of a block of their own, destroyed in reverse
order of creation ([class.temporary]/4). -/
@[std rule "class.temporary#4"]
def fullExpressionBlock (s : State) : State := { s with blocks := s.temps :: s.blocks, temps := [] }

/-- Every temporary of the full-expression persists for the lifetime of
the reference a for-range-initializer initializes ([class.temporary]/7):
they join the innermost block, in their order of creation. -/
@[std rule "class.temporary#7"]
def extendAll (s : State) : State :=
  match s.blocks with
  | b :: bs => { s with blocks := (b ++ s.temps) :: bs, temps := [] }
  | [] => s

/-- Initialize the `initializer_list` object `il` from a braced list
([dcl.init.list]/5): the backing array is materialized, a temporary of
the model class `backing` with one member per element, each initialized
from its element of the list; then the `initializer_list`, whose first
element is a pointer and whose second a length, is made to refer to it.
The pointer points to the array, standing in for one to its first
element: the model has no pointer arithmetic, and reaches element `i`
as member `i`. The result is the backing array, a temporary of the
full-expression still. -/
@[std rule "dcl.init.list#5" "conv.rval#1"]
def initListAt (m : Model) (s : State) (il : ObjId) (backing : Ty) (vs : List Int) : Behavior (State × ObjId) :=
  if (m.elements backing).length != vs.length then .illFormed .notAggregate
  else
    materialize m s backing (.braces vs) >>= fun (s, a) =>
      match childrenOf s il with
      | [p, n] =>
        match s.obj? p, s.obj? n with
        | some pb, some nb =>
          storeThrough m s { ty := pb.ty, loc := .object p } (.object a) >>= fun s =>
            writeThrough m s { ty := nb.ty, loc := .object n } vs.length >>= fun s => .defined (s, a)
        | _, _ => .undefined .noObject
      | _ => .illFormed .notScalar

/-- The structured bindings `names` of a declaration whose reference `e`
designates the pointer `p` and was declared at `depth`: `vᵢ` names an
lvalue that refers to the element `i` of what `e` refers to
([dcl.struct.bind]/8), a reference of the state with no extension of
its own. -/
@[std rule "dcl.struct.bind#8"]
def bindStructured (m : Model) (p : Ptr) (depth : Nat) (s : State) (names : List String) : Behavior State :=
  names.zipIdx.foldl (fun acc (n, i) =>
    acc >>= fun s =>
      subobjectGlvalue m i (s, p, .lvalue, none) >>= fun (s, q, _, _) =>
        .defined { s with refs := { name := n, ty := .lref q.ty, loc := q.loc, depth } :: s.refs }) (.defined s)

/-- One step of the machine. -/
def step (m : Model) (s : State) : Op → Behavior State
  | .var x ty init indet count =>
    if s.blocks.isEmpty then .illFormed .noBlock
    else if m.leavesReference ty init then .illFormed .referenceUninitialized
    else
      let bytes := List.replicate (count * m.sizeOf ty) (if indet then Byte.indeterminate else Byte.erroneous)
      let (s, r) := obtain s .automatic bytes false
      createObject m s ty r 0 init count >>= fun (s, o) =>
        .defined (inBlock (s.setName x o) o)
  | .staticVar x ty init =>
    if m.leavesReference ty init then .illFormed .referenceUninitialized else
    let (s, r) := obtain s .static (List.replicate (m.sizeOf ty) Byte.zero) false
    createObject m s ty r 0 init >>= fun (s, o) => .defined (s.setName x o)
  | .malloc x size =>
    let (s, r) := obtain s .dynamic (List.replicate size Byte.indeterminate) true
    .defined (s.setPtr x { ty := .named "void", loc := .storage r 0 })
  | .free x => do
    let p ← ptr s x
    match p.loc with
    | .null => .defined s
    | .storage r 0 => if allocated s r 0 0 then .defined (release s r) else .undefined .invalidPointer
    | .object o =>
      match s.obj? (s.resolve o) with
      | some ob =>
        if ob.offset == 0 && ob.parent.isNone && (s.region? ob.region).any (·.duration == .dynamic) &&
            allocated s ob.region 0 0 then
          .defined (release s ob.region)
        else .undefined .notDeletable
      | none => .undefined .notDeletable
    | _ => .undefined .invalidPointer
  | .newObject x ty init =>
    if m.leavesReference ty init then .illFormed .referenceUninitialized else
    let (s, r) := obtain s .dynamic (List.replicate (m.sizeOf ty) Byte.indeterminate) true
    createObject m s ty r 0 init >>= fun (s, o) => .defined (s.setPtr x { ty, loc := .object o })
  | .delete x => do
    let p ← ptr s x
    match p.loc with
    | .null => .defined s
    | .object o =>
      let o := s.resolve o
      match s.obj? o with
      | some ob =>
        if !(ob.offset == 0 && ob.parent.isNone && (s.region? ob.region).any (·.duration == .dynamic)) then
          .undefined .notDeletable
        else if ob.life != .alive then .undefined .destructorOutsideLifetime
        else .defined (release (s.endLifetime o) ob.region)
      | none => .undefined .notDeletable
    | _ => .undefined .invalidPointer
  | .placementNew x ty  q init => do
    if m.leavesReference ty init then .illFormed .referenceUninitialized
    let p ← ptr s q
    let (r, off) ← addressOf s p .invalidPointer
    let (s, o) ← createObject m s ty r off init
    .defined (s.setPtr x { ty, loc := .object o })
  | .destroy q => do
    let p ← ptr s q
    destroyThrough m s p
  | .startLifetimeAs x ty q => do
    if !m.implicitLifetime ty then .illFormed .notImplicitLifetime
    else
      let p ← ptr s q
      let (r, off) ← addressOf s p .lifetimePrecondition
      if !allocated s r off (m.sizeOf ty) then .undefined .lifetimePrecondition
      else
        let (s, parent) ← reuse m s ty r off
        let (s, o) := create m s ty 1 r off parent .alive true
        let s := linkReplacements s o
        .defined (s.setPtr x { ty, loc := .object o })
  | .startLifetime q => do
    let p ← ptr s q
    if !(m.implicitLifetime p.ty && m.aggregate p.ty) then .illFormed .notImplicitLifetime
    else
      match p.loc with
      | .object o =>
        let o := s.resolve o
        match s.obj? o with
        | some ob =>
          if ob.ty.stripConst != p.ty.stripConst then .undefined .noObject
          else if ob.life == .alive then .defined s
          else .defined (activateAlone s o)
        | none => .undefined .noObject
      | _ => .undefined .noObject
  | .launder x q => do
    let p ← ptr s q
    if p.ty.isVoid || p.ty.isFunction then .illFormed .notAnObjectPointer
    else
      let (r, off) ← addressOf s p .launderPrecondition
      match s.liveObjectAt p.ty r off with
      | some o => .defined (s.setPtr x { p with loc := .object o })
      | none => .undefined .launderPrecondition
  | .cast x ty q => do
    let p ← ptr s q
    match p.loc with
    | .object o =>
      let o := s.resolve o
      match s.obj? o with
      | none => .defined (s.setPtr x { ty, loc := .object o })
      | some ob =>
        if ob.ty.stripConst == ty.stripConst && ob.count == 1 then
          .defined (s.setPtr x { ty, loc := .object o })
        else
          let same := (s.objectsOverlapping ob.region ob.offset 1).filter fun b =>
            (s.obj? b).any fun bb =>
              bb.offset == ob.offset && bb.life == .alive && bb.ty.stripConst == ty.stripConst && bb.count == 1
          match same.find? fun b => pointerInterconvertible m s o b with
          | some b => .defined (s.setPtr x { ty, loc := .object b })
          | none =>
            match pointAt m s ty ob.region ob.offset with
            | (s, some b) => .defined (s.setPtr x { ty, loc := .object b })
            | (s, none) => .defined (s.setPtr x { ty, loc := .object o })
    | .storage r off =>
      match pointAt m s ty r off with
      | (s, some b) => .defined (s.setPtr x { ty, loc := .object b })
      | (s, none) => .defined (s.setPtr x { ty, loc := .storage r off })
    | loc => .defined (s.setPtr x { ty, loc })
  | .addr x var =>
    match s.name? var with
    | some o =>
      let o := s.resolve o
      match s.obj? o with
      | some ob => .defined (s.setPtr x { ty := ob.ty, loc := .object o })
      | none => .illFormed (.unbound var)
    | none => .illFormed (.unbound var)
  | .member x q i => do
    let p ← ptr s q
    let (s, o) ← deref m s p
    match s.obj? o with
    | none => .undefined .noObject
    | some ob =>
      if ob.ty.stripConst != p.ty.stripConst then .undefined .typeInaccessible
      else if ob.life != .alive && ob.life != .constructing && ob.life != .destructing then
        .undefined .outsideLifetime
      else
        match (childrenOf s o)[i]? with
        | some c =>
          match s.obj? c with
          | some cb => .defined (s.setPtr x { ty := cb.ty, loc := .object c })
          | none => .illFormed (.unbound x)
        | none => .illFormed (.unbound x)
  | .read v q => do
    let p ← ptr s q
    let (s, value) ← readThrough m s p
    .defined (s.setVal v value)
  | .write q n => do
    let p ← ptr s q
    writeThrough m s p n
  | .memcpy dst src n => do
    let pd ← ptr s dst
    let ps ← ptr s src
    let (rs, offs) ← addressOf s ps .invalidPointer
    let (rd, offd) ← addressOf s pd .invalidPointer
    if !(allocated s rs offs n && allocated s rd offd n) then .undefined .invalidPointer
    else if (match ps.loc with | .object o => !s.alive (s.resolve o) | _ => false) then .undefined .outsideLifetime
    else if (match pd.loc with | .object o => !s.alive (s.resolve o) | _ => false) then .undefined .outsideLifetime
    else if (match pd.loc with
             | .object o => (s.obj? (s.completeObject (s.resolve o))).any Obj.isConst
             | _ => false) then .undefined .modifiesConst
    else
      let s := match ps.loc with | .object o => s.touch (s.resolve o) | _ => s
      let s := match pd.loc with | .object o => s.touch (s.resolve o) | _ => s
      let s := copyRange s rs offs rd offd n
      .defined (s.updateRegion rd fun rg =>
        { rg with implicit := rg.implicit ++ [{ offset := offd, size := n, epochObjects := s.objects.length, epochClock := s.clock + 1 }] })
  | .storeBytes q bs => do
    let p ← ptr s q
    let (r, off) ← addressOf s p .invalidPointer
    if !allocated s r off bs.length then .undefined .invalidPointer
    else if (match p.loc with | .object o => !s.alive (s.resolve o) | _ => false) then .undefined .outsideLifetime
    else
      let s := match p.loc with | .object o => s.touch (s.resolve o) | _ => s
      .defined (writeBytes s r off (bs.map Byte.byte))
  | .nowInit x q => do
    let p ← ptr s q
    .defined (s.setPtr x p)
  | .nullPtr x ty => .defined (s.setPtr x { ty, loc := .null })
  | .loadPtr x q => do
    let p ← ptr s q
    let (s, l) ← loadThrough m s p
    match p.ty.stripConst with
    | .ptr t => .defined (s.setPtr x { ty := t, loc := l })
    | _ => .illFormed .notScalar
  | .storePtr q x => do
    let p ← ptr s q
    let v ← ptr s x
    storeThrough m s p v.loc
  | .assign dst src => do
    let pd ← ptr s dst
    let ps ← ptr s src
    assignThrough m s pd ps
  | .call _ f _ _ => .illFormed (.badCall f)
  | .ref r ty init =>
    if s.blocks.isEmpty then .illFormed .noBlock
    else
      bindRef m s ty init >>= fun (s, ty, loc) =>
        .defined { s with refs := { name := r, ty, loc, depth := s.blocks.length } :: s.refs }
  | .useRef x r => glvalue m s (.name r) >>= fun (s, p, _, _) => .defined (s.setPtr x p)
  | .refMember x q name holder =>
    glvalue m s (.member q name holder) >>= fun (s, p, _, _) => .defined (s.setPtr x p)
  | .varRefs x ty inits paren =>
    if s.blocks.isEmpty then .illFormed .noBlock
    else
      bindMembers m s ty inits (if paren then .parenthesizedAggregate else .bracedAggregate) >>= fun (s, l) =>
        let (s, r) := obtain s .automatic (List.replicate (m.sizeOf ty) Byte.erroneous) false
        createObject m s ty r 0 (.braces []) 1 >>= fun (s, o) =>
          let s := inBlock (s.setName x o) o
          let made : List MemberRef := l.map fun (name, ty, loc) => { holder := o, name, ty, loc }
          .defined { s with memberRefs := s.memberRefs ++ made }
  | .newRefs x ty inits =>
    bindMembers m s ty inits .newInitializer >>= fun (s, l) =>
      let (s, r) := obtain s .dynamic (List.replicate (m.sizeOf ty) Byte.indeterminate) true
      createObject m s ty r 0 (.braces []) 1 >>= fun (s, o) =>
        let made : List MemberRef := l.map fun (name, ty, loc) => { holder := o, name, ty, loc }
        .defined ({ s with memberRefs := s.memberRefs ++ made }.setPtr x { ty, loc := .object o })
  | .temporary x ty init =>
    materialize m s ty init >>= fun (s, o) => .defined (s.setPtr x { ty, loc := .object o })
  | .endFullExpression => endBlockPlain m (fullExpressionBlock s)
  | .forRange r ty init =>
    if s.blocks.isEmpty then .illFormed .noBlock
    else
      bindRef m s ty init .forRange >>= fun (s, ty, loc) =>
        let s := if s.temps.isEmpty then s else extendAll (s.note .forRangeInitializer)
        .defined { s with refs := { name := r, ty, loc, depth := s.blocks.length } :: s.refs }
  | .structuredBinding e ty init names =>
    if s.blocks.isEmpty then .illFormed .noBlock
    else
      bindRef m s ty init .structuredBinding >>= fun (s, ty, loc) =>
        let s := { s with refs := { name := e, ty, loc, depth := s.blocks.length } :: s.refs }
        bindStructured m { ty := ty.referred, loc } s.blocks.length s names >>= fun s =>
          -- The declaration ends, and the temporaries no reference
          -- extended end with it.
          let s := if s.temps.isEmpty then s else s.note .structuredBindingTemporaries
          endBlockPlain m (fullExpressionBlock s)
  | .initList x ty backing vs =>
    if s.blocks.isEmpty then .illFormed .noBlock
    else
      let (s, r) := obtain s .automatic (List.replicate (m.sizeOf ty) Byte.erroneous) false
      createObject m s ty r 0 .default 1 >>= fun (s, o) =>
        initListAt m s o backing vs >>= fun (s, a) =>
          -- The array is extended before the variable joins the block,
          -- so that it is destroyed after the variable.
          let s := extendTemporary ((s.note .backingArray).note .lifetimeExtension) a
          .defined (inBlock (s.setName x o) o)
  | .returnList q backing vs =>
    ptr s q >>= fun p => deref m s p >>= fun (s, o) =>
      initListAt m s o backing vs >>= fun (s, _) => endBlockPlain m (fullExpressionBlock s)
  | .addTo q k => do
    let p ← ptr s q
    let (s, v) ← readThrough m s p
    match v with
    | .int n => writeThrough m s p (n + k)
    | _ => .undefined .indeterminateValue
  | .ifZero v op =>
    match s.val? v with
    | some (.int 0) => step m s op
    | some _ => .defined s
    | none => .illFormed (.unbound v)
  | .beginBlock => .defined { s with blocks := [] :: s.blocks }
  | .endBlock => endBlockPlain m s


/-- A call: the callee's parameters are bound to the arguments' pointer
values with the parameters' pointee types, the callee's body runs in a
block of its own with its own names on the caller's objects, its block
ends, and the pointer it returns, if any, is read after that, so that a
pointer to one of its automatic objects comes back invalid. The
caller's names, pointers and values are restored. `exec` runs the body. -/
def call (m : Model) (exec : State → Trace → Behavior State) (s : State) (x : Option String) (f : String)
    (args : List String) (refs : List RefInit := []) : Behavior State :=
  match m.function? f with
  | none => .illFormed (.badCall f)
  | some fd =>
    if fd.params.length != args.length || fd.refParams.length != refs.length then .illFormed (.badCall f)
    else
      let bound : Behavior (List (String × Ptr)) :=
        (fd.params.zip args).foldl (fun acc ((pn, pty), a) =>
          acc >>= fun l => ptr s a >>= fun p => .defined (l ++ [(pn, { p with ty := pty })])) (.defined [])
      bound >>= fun l =>
        -- The reference parameters are initialized in the caller
        -- ([expr.call]/7): a temporary one binds to stays with the
        -- caller's full-expression ([class.temporary]/6).
        let params : Behavior (State × List NamedRef) :=
          (fd.refParams.zip refs).foldl (fun acc ((rn, rty), init) =>
            acc >>= fun (s, bs) =>
              bindRef m s rty init .parameter >>= fun (s, ty, loc) =>
                .defined (s, { name := rn, ty, loc, depth := s.blocks.length + 1 } :: bs)) (.defined (s, []))
        params >>= fun (s₁, bs) =>
          let callee : State :=
            { s₁ with names := [], ptrs := l, vals := [], temps := [], blocks := [] :: s₁.blocks,
                      refs := bs ++ s₁.refs.map (fun (b : NamedRef) => { b with hidden := b.hidden + 1 }) }
          exec callee fd.body >>= fun s' =>
            -- A returned reference is bound by the return statement,
            -- before the callee's block ends ([stmt.return]/6).
            let returned : Behavior (State × Bool) :=
              match fd.retRef with
              | none => .defined (s', false)
              | some (rty, init) =>
                bindRef m s' rty init .returned >>= fun (s', ty, loc) =>
                  .defined (s'.setPtr "return" { ty := ty.referred, loc }, true)
            returned >>= fun (s', byRef) =>
              step m s' .endBlock >>= fun s'' =>
                let result := if byRef then s''.ptr? "return" else fd.ret.bind s''.ptr?
                let back : State :=
                  { s'' with names := s.names, ptrs := afterBody s'' s.ptrs, vals := s.vals, temps := s₁.temps ++ s''.temps,
                             refs := s''.refs.map (fun (b : NamedRef) => { b with hidden := b.hidden - 1 }) }
                match x, result with
                | some x, some p => .defined (back.setPtr x p)
                | some _, none => .illFormed (.badCall f)
                | none, _ => .defined back

/-- The object a creation operation just made under construction, if it
is one: a definition, `new` or placement `new` of a class with a
constructor body and a default or value initializer. -/
def ctorTarget (m : Model) (s : State) : Op → Option ObjId
  | .var x ty init _ count =>
    if count == 1 && (m.ctorOf? ty).isSome && (init == .default || init == .value) then s.name? x else none
  | .newObject x ty init | .placementNew x ty _ init =>
    if (m.ctorOf? ty).isSome && (init == .default || init == .value) then
      (s.ptr? x).bind fun p => match p.loc with | .object o => some o | _ => none
    else none
  | _ => none

/-- The two phases of a constructor ([class.base.init]/15): the elements
in declaration order, each from its mem-initializer or by
default-initialization, its lifetime beginning when its initialization
completes ([basic.life]/2); then the body, in a block of its own with
`this` bound to the object under construction; the object's lifetime
begins when the constructor returns ([class.base.init]/11). A
mem-initializer that reads an element whose initialization has not
completed reads an object outside its lifetime ([basic.life]/8). -/
@[std rule "class.base.init#15" "class.base.init#11" "class.base.init#12"]
def construct (m : Model) (exec : State → Trace → Behavior State) (s : State) (o : ObjId) : Behavior State :=
  match s.obj? o with
  | none => .illFormed (.unbound "this")
  | some ob =>
    match m.ctorOf? ob.ty with
    | none => .defined s
    | some cd =>
      let kids := childrenOf s o
      let initialized : Behavior State :=
        (m.layout ob.ty).zipIdx.foldl (fun acc ((e, _), i) =>
          acc >>= fun s =>
            match kids[i]? with
            | none => .defined s
            | some c =>
              match s.obj? c with
              | none => .defined s
              | some cb =>
                match cd.memInits.find? (·.1 == i) with
                | some (_, .value v) => applyInit m s c e cb.region cb.offset v >>= fun s => .defined (activate s c)
                | some (_, .fromMember j) =>
                  match kids[j]? with
                  | none => .illFormed (.unbound "member")
                  | some cj =>
                    readThrough m s { ty := e, loc := .object cj } >>= fun (s, _) =>
                      match s.obj? cj with
                      | some cjb =>
                        let s := writeBytes s cb.region cb.offset (bytesAt s cjb.region cjb.offset (m.sizeOf e))
                        .defined (activate s c)
                      | none => .defined s
                | none => applyInit m s c e cb.region cb.offset .default >>= fun s => .defined (activate s c))
          (.defined s)
      initialized >>= fun s₀ =>
        -- The members of reference type: each from its mem-initializer,
        -- else from its default member initializer, and a temporary
        -- expression in either is ill-formed ([class.base.init]/8, /13).
        let refsBound : Behavior State :=
          (m.refMembers ob.ty).foldl (fun acc mem =>
            acc >>= fun st =>
              let bindAt (init : RefInit) (site : Site) : Behavior State :=
                bindRef m st mem.ty init site >>= fun (st, ty, loc) =>
                  .defined { st with memberRefs := st.memberRefs ++ [{ holder := o, name := mem.name, ty, loc }] }
              match cd.refInits.find? (·.1 == mem.name) with
              | some (_, init) => bindAt init .memInitializer
              | none =>
                match m.refDefaults.find? (fun d => d.1 == ob.ty.stripConst && d.2.1 == mem.name) with
                | some (_, _, init) => bindAt init .defaultMemberInitializer
                | none => .illFormed .referenceUninitialized)
            (.defined (s₀.setPtr "this" { ty := ob.ty, loc := .object o }))
        refsBound >>= fun s₁ =>
        let s : State := { s₁ with ptrs := s₀.ptrs }
        let callee : State :=
          { s with names := [], ptrs := [("this", { ty := ob.ty, loc := .object o })], vals := [],
                   blocks := [] :: s.blocks }
        exec callee cd.body >>= fun s' =>
          step m s' .endBlock >>= fun s'' =>
            .defined (activateAlone { s'' with names := s.names, ptrs := afterBody s'' s.ptrs, vals := s.vals } o)

/-- The two phases of a destructor ([class.dtor]/13). The object's
lifetime ends when the destructor is invoked ([class.dtor]/18,
[basic.life]/2), and invoking it for an object outside its lifetime is
undefined. The body runs first, in a block of its own with `this` bound
to the object, whose members are still within their lifetimes
([class.cdtor]/1). Then the members are destroyed in reverse order of
declaration and then the bases, each by its own destructor. A member of
class type with a non-trivial destructor whose lifetime the body ended
is destroyed a second time, which is undefined unless an object of its
type was created in its place. A scalar and a union have no destructor
to run: the lifetime ends, and that of everything nested within. -/
@[std rule "class.dtor#13" "class.dtor#18" "class.cdtor#1" "basic.life#2"]
def destructWithin (m : Model) (exec : State → Trace → Behavior State) : Nat → State → ObjId → Behavior State
  | 0, _, _ => .illFormed .fuel
  | fuel + 1, s, o =>
    match s.obj? o with
    | none => .undefined .noObject
    | some ob =>
      if ob.life != .alive then .undefined .destructorOutsideLifetime
      else if !m.isClass ob.ty then .defined (s.endLifetime o)
      else
        let s := s.updateObj o fun ob => { ob with life := .destructing }
        let afterBody : Behavior State :=
          match m.dtorOf? ob.ty with
          | none => .defined s
          | some dd =>
            let callee : State :=
              { s with names := [], ptrs := [("this", { ty := ob.ty, loc := .object o })], vals := [],
                       blocks := [] :: s.blocks }
            exec callee dd.body >>= fun s' =>
              step m s' .endBlock >>= fun s'' =>
                .defined { s'' with names := s.names, ptrs := afterBody s'' s.ptrs, vals := s.vals }
        afterBody >>= fun s =>
          (childrenOf s o).reverse.foldl (fun acc c =>
            acc >>= fun s =>
              match s.obj? c with
              | none => .defined s
              | some cb =>
                if cb.life == .alive then destructWithin m exec fuel s c
                else if cb.life == .ended && m.nontrivialDtor cb.ty then
                  match s.liveObjectAt cb.ty cb.region cb.offset with
                  | some c' => destructWithin m exec fuel s c'
                  | none => .undefined .destructorOutsideLifetime
                else .defined s) (.defined s) >>= fun s =>
            .defined ((s.endLifetime o).updateObj o fun ob => { ob with life := .ended })

/-- `p->~T()` for a class whose destruction runs a destructor body: the
checks of `destroyThrough`, then the two phases. -/
@[std rule "class.dtor#16" "class.dtor#18"]
def destroyWith (m : Model) (exec : State → Trace → Behavior State) (s : State) (p : Ptr) : Behavior State := do
  let (s, o) ← deref m s p
  match s.obj? o with
  | none => .undefined .noObject
  | some ob =>
    if ob.ty.stripConst != p.ty.stripConst then .undefined .wrongDestructor
    else destructWithin m exec (m.depth + 1) s o

/-- `delete p;` for such a class: the destructor, then the storage is
released. -/
@[std rule "expr.delete#5" "basic.stc.dynamic.deallocation#5"]
def deleteWith (m : Model) (exec : State → Trace → Behavior State) (s : State) (o : ObjId) (ob : Obj) :
    Behavior State :=
  if !(ob.offset == 0 && ob.parent.isNone && (s.region? ob.region).any (·.duration == .dynamic)) then
    .undefined .notDeletable
  else destructWithin m exec (m.depth + 1) s o >>= fun s => .defined (release s ob.region)

/-- Block exit when some automatic object's destruction runs a
destructor body: the objects are destroyed in reverse order of creation,
each by its destructor, and then their storage is released
([class.dtor]/14, [basic.stc.auto]/1). -/
@[std rule "class.dtor#14" "basic.life#11" "basic.stc.auto#1"]
def endBlockWith (m : Model) (exec : State → Trace → Behavior State) (s : State) : Behavior State :=
  match s.blocks with
  | [] => .illFormed .noBlock
  | b :: bs =>
    let s := { s.endRefs with blocks := bs }
    let destroyed : Behavior State := b.reverse.foldl (fun acc o =>
      acc >>= fun s =>
        match s.obj? o with
        | some ob =>
          if !m.nontrivialDtor ob.ty then .defined s
          else if ob.life == .alive then destructWithin m exec (m.depth + 1) s o
          else
            match s.liveObjectAt ob.ty ob.region ob.offset with
            | some o' => destructWithin m exec (m.depth + 1) s o'
            | none => .undefined .implicitDestructor
        | none => .defined s) (.defined s)
    destroyed >>= fun s =>
      .defined (b.foldl (fun s o =>
        match s.obj? o with
        | some ob => release s ob.region
        | none => s) s)

/-- The object an operation is about to destroy, when its destruction
runs a destructor body: the pointee of an explicit destructor call or of
a `delete`. -/
def dtorTarget (m : Model) (s : State) (q : String) : Option (Ptr × ObjId × Obj) :=
  (s.ptr? q).bind fun p =>
    match p.loc with
    | .object o =>
      let o := s.resolve o
      (s.obj? o).bind fun ob => if m.runsDtorBody ob.ty then some (p, o, ob) else none
    | _ => none

/-- Does the innermost block hold an object whose destruction runs a
destructor body? -/
def blockRunsDtorBody (m : Model) (s : State) : Bool :=
  match s.blocks with
  | b :: _ => b.any fun o => (s.obj? o).any fun ob => m.runsDtorBody ob.ty
  | [] => false

/-- Run a trace from a state, within `fuel` operations counting the
operations of every called body. -/
def exec (m : Model) : Nat → State → Trace → Behavior State
  | 0, _, _ => .illFormed .fuel
  | _, s, [] => .defined s
  | fuel + 1, s, op :: ops =>
    let s := { s with clock := s.clock + 1 }
    (match op with
     | .call x f args refs => call m (exec m fuel) s x f args refs
     | .endFullExpression =>
       let s := fullExpressionBlock s
       if blockRunsDtorBody m s then endBlockWith m (exec m fuel) s else endBlockPlain m s
     | .destroy q =>
       match dtorTarget m s q with
       | some (p, _, _) => destroyWith m (exec m fuel) s p
       | none => step m s op
     | .delete q =>
       match dtorTarget m s q with
       | some (_, o, ob) => deleteWith m (exec m fuel) s o ob
       | none => step m s op
     | .endBlock => if blockRunsDtorBody m s then endBlockWith m (exec m fuel) s else step m s op
     | .ifZero v op' =>
       -- The guarded operation runs as the trace would run it, so that a
       -- guarded `delete` runs the destructor body.
       match s.val? v with
       | some (.int 0) => exec m fuel s [op']
       | some _ => .defined s
       | none => .illFormed (.unbound v)
     | _ =>
       step m s op >>= fun s' =>
         match ctorTarget m s' op with
         | some o => construct m (exec m fuel) s' o
         | none => .defined s') >>= fun s => exec m fuel s ops

/-- The fuel a trace is given: enough for every operation and for every
body a call can run, at the model's size. -/
def fuelFor (m : Model) (t : Trace) : Nat :=
  (t.length + 2) * (2 + (m.functions.map (·.body.length + 2)).sum + (m.ctors.map (·.body.length + 2)).sum +
    (m.dtors.map (·.body.length + 2)).sum)

/-- Run a trace from a state. -/
def runFrom (m : Model) (s : State) (t : Trace) : Behavior State := exec m (fuelFor m t) s t

/-- Run a trace from the initial state, inside one block. -/
def run (m : Model) (t : Trace) : Behavior State := runFrom m {} (.beginBlock :: t)

/-- Destroy an object, as its destructor does, from a state. -/
def destruct (m : Model) (s : State) (o : ObjId) : Behavior State :=
  destructWithin m (exec m (fuelFor m [])) (m.depth + 1) s o

/-- The objects whose lifetime the destruction of `o` ends: those within
their lifetime before it and not after. -/
def destroyedBy (m : Model) (s : State) (o : ObjId) : Option (List ObjId) :=
  (destruct m s o).state?.map fun s' =>
    (List.range s.objects.length).filter fun x => s.alive x && !s'.alive x

end Machine

end Overload.Object
