-- Overload/Lending/Shared.lean                                        -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Lending.Warrant

/-!
# A shared owner is a handle onto a count

`docs/decisions.md#shared-owners`. Owning is what a destructor destroys
(`decisions.md#owning-definition`), and a `shared_ptr`'s destructor
destroys the pointee or not according to a count. The account taken
here is the author's: the count is an invented object that owns the
pointee, and each `shared_ptr` is a handle onto the count. The
definition of owning is unchanged.

`Shared.count` is a model class with a counter, a pointer to the
pointee and a pointer to itself, and its destructor deletes the
pointee. `Shared.sharedPtr` holds a `const Count*`. Its copy increments
the counter, and its destructor decrements it and deletes the count
when it reaches zero, as [util.smartptr.shared.dest]/1 says the last
`shared_ptr` deletes what it owns and /2 that the others report one
less.

Two operations of the machine came in for this: `Op.addTo`, a compound
assignment, and `Op.ifZero`, an `if` that guards one operation. Without
a conditional the destructor body is the same on every run and cannot
delete the count at zero alone.

The count is its own owner. A `shared_ptr` reaches it through a pointer
to `const`, so what it holds is read-only, and the counter is changed
only through the count's `self` member, the count's own non-const
pointer to itself, inside the bodies of the copy and the destructor.

Out of the fragment: an empty `shared_ptr`, whose destructor would need a
second conditional, `weak_ptr`, the aliasing constructor, custom
deleters, and the atomicity of the count. Nothing here is a rule of the
Standard: the `shared_ptr` sentences are cited as the library's
behaviour, the way [lib.types.movedfrom]/1 is, and the count is a
definition.
-/

namespace Overload.Lending.Shared

open Object Object.Machine Pointers

/-- The count: `struct Count { int n; int* p; Count* self; ~Count() { delete p; } };` -/
def count : Ty := .named "Count"

/-- The handle: `struct SharedPtr { const Count* c; };` with the copy and
destructor below. -/
def sharedPtr : Ty := .named "SharedPtr"

/-- `++c->self->n;` for a `const Count* c`: the counter is changed through
the count's own pointer to itself. -/
def retain (c : String) : Trace := [.member "a_s" c 2, .loadPtr "a_k" "a_s", .member "a_n" "a_k" 0, .addTo "a_n" 1]

/-- `Count* k = sp->c->self; if (--k->n == 0) delete k;`, the release of
the count a `shared_ptr` `*sp` holds. -/
@[std rule "util.smartptr.shared.dest#1"]
def release (sp : String) : Trace :=
  [.member "r_c" sp 0, .loadPtr "r_p" "r_c", .member "r_s" "r_p" 2, .loadPtr "r_k" "r_s", .member "r_n" "r_k" 0,
   .addTo "r_n" (-1), .read "r_v" "r_n", .ifZero "r_v" (.delete "r_k")]

/-- The classes of `Warrant.model`, and:
`~Count() { delete p; }`;
`~SharedPtr() { release(this); }`;
`void share(SharedPtr* dst, const SharedPtr* src) { dst->c = src->c; ++dst->c->self->n; }`, the copy
constructor `SharedPtr dst(*src)` on a value-initialized `dst`;
`void assignShared(SharedPtr* dst, const SharedPtr* src)`, the copy
assignment, which retains the source's count and then releases its own,
as `shared_ptr(r).swap(*this)` does;
`void moveShared(SharedPtr* dst, SharedPtr* src) { dst->c = src->c; src->c = nullptr; }`, the move
constructor;
`int& getShared(const SharedPtr* w) { return *w->c->p; }`. -/
def model : Model :=
  { Warrant.model with
      program := Warrant.model.program ++
        [ .class "Count", .special count { kind := .dtor }, .member count { name := "n", ty := int }
        , .member count { name := "p", ty := pint }, .member count { name := "self", ty := .ptr count }
        , .class "SharedPtr", .special sharedPtr { kind := .dtor }
        , .member sharedPtr { name := "c", ty := .ptr (.const count) } ]
      dtors := Warrant.model.dtors ++
        [ { cls := count, body := [.member "pp" "this" 1, .loadPtr "q" "pp", .delete "q"] }
        , { cls := sharedPtr, body := release "this" } ]
      functions := Warrant.model.functions ++
        [ { name := "share", params := [("dst", sharedPtr), ("src", sharedPtr)]
            body := [.member "sc" "src" 0, .loadPtr "c" "sc"] ++ retain "c" ++
              [.member "dc" "dst" 0, .storePtr "dc" "c"] }
        , { name := "assignShared", params := [("dst", sharedPtr), ("src", sharedPtr)]
            body := [.member "sc" "src" 0, .loadPtr "c" "sc"] ++ retain "c" ++ release "dst" ++
              [.member "dc" "dst" 0, .storePtr "dc" "c"] }
        , { name := "moveShared", params := [("dst", sharedPtr), ("src", sharedPtr)]
            body := [.member "sc" "src" 0, .loadPtr "c" "sc", .member "dc" "dst" 0, .storePtr "dc" "c",
                     .nullPtr "z" (.const count), .storePtr "sc" "z"] }
        , { name := "getShared", params := [("w", sharedPtr)]
            body := [.member "wc" "w" 0, .loadPtr "c" "wc", .member "cp" "c" 1, .loadPtr "q" "cp"]
            ret := some "q" } ] }

/-- The count made by the owner of `x`:
`Count* k = new Count{}; k->n = 1; k->p = x; k->self = k;`. -/
def made (k x : String) : Trace :=
  [.newObject k count .value, .member (k ++ "_n") k 0, .write (k ++ "_n") 1, .member (k ++ "_p") k 1,
   .storePtr (k ++ "_p") x, .member (k ++ "_s") k 2, .storePtr (k ++ "_s") k]

/-- The first `shared_ptr` onto the count `k`, in the block now open:
`SharedPtr name{}; name.c = k;`, leaving `&name` in `name ++ "_"`. -/
def holder (name k : String) : Trace :=
  [.var name sharedPtr .value, .addr (name ++ "_") name, .member (name ++ "_c") (name ++ "_") 0,
   .storePtr (name ++ "_c") k]

/-- A copy of the `shared_ptr` `src`: `SharedPtr name(src);`. -/
def copyOf (name src : String) : Trace :=
  [.var name sharedPtr .value, .addr (name ++ "_") name, .call none "share" [name ++ "_", src ++ "_"]]

/-- `int* x = new int(7);`, its count, and `a` onto it:
`shared_ptr<int> a(new int(7));`. -/
def start : Trace := fresh "x" 7 ++ made "k" "x" ++ holder "a" "k"

/-- A state and the objects of interest in it: the `int`, the count, and
the `shared_ptr`s by name. -/
def objects (t : Trace) (names : List String) : Option (State × ObjId × ObjId × List ObjId) :=
  (run model t).state?.bind fun s =>
    (s.ptr? "x").bind fun px => (s.ptr? "k").bind fun pk =>
      match px.loc, pk.loc with
      | .object x, .object k => (names.mapM s.name?).map fun os => (s, x, k, os)
      | _, _ => none

/-- The counter, read: `k->n`, the `use_count()` of each `shared_ptr`. -/
def useCount (t : Trace) : Option Value := (run model (t ++ [.read "u" "k_n"])).state?.bind (·.val? "u")

/-- `a`, and a copy `b`. -/
def twoCopies : Trace := start ++ copyOf "b" "a"

/-- `a`, and a copy `b` in a block that has ended. -/
def lastCopy : Trace := start ++ [.beginBlock] ++ copyOf "b" "a" ++ [.endBlock]

/-- Two lists of objects with the same members. -/
def sameObjects (l l' : List ObjId) : Bool := l.all l'.contains && l'.all l.contains

/-- The `reach` of each `shared_ptr` but the last is its own: the
object and its member, and neither the count nor the pointee. The last
one's contains the count and, through the count's destructor, the
pointee. The count's contains the pointee. -/
theorem shared_owner_reach :
    ((objects twoCopies ["a", "b"]).map fun (s, x, k, os) =>
      os.all (fun o => sameObjects (reach model s o) (o :: s.subobjectsOf o)) &&
        sameObjects (reach model s k) (x :: k :: s.subobjectsOf k))
      = some true ∧
    ((objects lastCopy ["a"]).map fun (s, x, k, os) =>
      os.all fun o => (reach model s o).contains k && (reach model s o).contains x) = some true := by decide

/-- The counter is the `use_count()`: one for `a` alone, two after a copy,
and one again after the copy is destroyed. -/
@[std note "util.smartptr.shared.dest#2"]
theorem destruction_decrements :
    useCount start = some (.int 1) ∧ useCount twoCopies = some (.int 2) ∧ useCount lastCopy = some (.int 1) := by
  decide

/-- The state after `Owner u` holds `int* x = new int(7)`: the `unique_ptr`
shape, with `u` and the `int`. -/
def unique : Option (State × ObjId × ObjId) :=
  (run model (fresh "x" 7 ++ holding cOwner "u" "x")).state?.bind fun s =>
    (s.name? "u").bind fun u =>
      (s.ptr? "x").bind fun p => match p.loc with | .object x => some (s, u, x) | _ => none

/-- Owning holds unchanged of the count. The count owns the pointee, as
the `unique_ptr` shape does, and a `shared_ptr` with a copy beside it
owns neither the count nor the pointee. The pointee is the same object
in both runs, made by the same operation. So `owns`, unchanged,
separates a `shared_ptr` from the `unique_ptr` shape, and puts the
owning where the account puts it, in the count. -/
theorem count_owns :
    ((objects twoCopies ["a", "b"]).map fun (s, x, k, os) =>
      (x, owns model s k x, os.any fun o => owns model s o x || owns model s o k)) = some (0, true, false) ∧
    (unique.map fun (s, u, x) => (x, owns model s u x)) = some (0, true) := by decide

/-! ## The three facts, on the `shared_ptr` -/

/-- The `shared_ptr` as the warrant sees it: `operator*` gives `T&` in
every qualification, as the handle's read does. -/
def wrapper : Wrapper := { ty := sharedPtr, get := "getShared", read := Read.handle int }

/-- The operations that end the hold of the `shared_ptr` `w`: its block
ends; it is assigned from another `shared_ptr` onto another `int`; or it
is moved into a new `shared_ptr` `d`. -/
def ending : Warrant.End → Trace
  | .destroyed => [.endBlock]
  | .assigned => fresh "y" 9 ++ made "j" "y" ++ holder "o" "j" ++ [.call none "assignShared" ["w_", "o_"]]
  | .movedFrom => [.var "d" sharedPtr .value, .addr "d_" "d", .call none "moveShared" ["d_", "w_"]]

/-- The consumer of `Warrant.keeps` on a `shared_ptr` `w`. With `others`,
a copy `c` made before `w`'s block lives on outside it, and `w` is not
the last; without, `w` is the only one. -/
def keeps (others : Bool) (e : Warrant.End) : Trace :=
  fresh "x" 7 ++ made "k" "x" ++
    (if others then holder "c" "k" ++ [.beginBlock] ++ copyOf "w" "c" else [.beginBlock] ++ holder "w" "k") ++
    [.call (some "r") wrapper.get ["w_"]] ++ ending e ++ [.read "v" "r"]

/-- The first fact on one run. -/
def outlivesOn (others : Bool) (e : Warrant.End) : Bool :=
  (run model (keeps others e)).state?.bind (·.val? "v") == some (.int 7)

/-- The second fact on one run: a copy reads the same object. -/
def copyAgreesOn : Bool :=
  ((run model (fresh "x" 7 ++ made "k" "x" ++ holder "w" "k" ++ copyOf "c" "w" ++
    [.call (some "r1") wrapper.get ["w_"], .call (some "r2") wrapper.get ["c_"]])).state?.map fun s =>
    (s.ptr? "r1").isSome && s.ptr? "r1" == s.ptr? "r2") == some true

/-- The three facts as `Warrant.holdsOn` takes them, the first on a
`shared_ptr` that is the only one. -/
def holdsOn : Bool :=
  [Warrant.End.destroyed, .assigned, .movedFrom].all (outlivesOn false) && copyAgreesOn && wrapper.read.readsLvalue

/-- The `shared_ptr` keeps the second fact and the third, and the first
only while it is not the last. A reference read through one outlives
its destruction or its assignment when a copy is alive, and does not
when it is the last: its destruction or assignment releases the count,
the count deletes the pointee, and the read is through an invalid
pointer. A move keeps the count's number, and the reference survives
it either way. So the `shared_ptr` fails the warrant as the `unique_ptr`
shape fails it, at the last copy, and passes where the handle passes
while another copy holds the count. -/
theorem shared_ptr_warrant :
    outlivesOn false .destroyed = false ∧ outlivesOn false .assigned = false ∧ outlivesOn false .movedFrom = true ∧
    outlivesOn true .destroyed = true ∧ outlivesOn true .assigned = true ∧ outlivesOn true .movedFrom = true ∧
    copyAgreesOn = true ∧ wrapper.read.readsLvalue = true ∧ holdsOn = false ∧
    run model (keeps false .destroyed) = .undefined .invalidPointer := by decide

end Overload.Lending.Shared
