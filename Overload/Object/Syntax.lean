-- Overload/Object/Syntax.lean                                        -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Object.Storage

/-!
# The operations of the abstract machine

The syntax of a trace: how a definition initializes its object, the
operations, and a function as a trace with pointer parameters. The
meaning is in `Overload/Object/Machine.lean`; the syntax is separate so
that the model (`Overload/Object/Model.lean`) can carry the functions a
trace calls.
-/

namespace Overload.Object

/-- How a definition or a `new` initializes the object. -/
inductive Init where
  /-- No initializer: default-initialization ([dcl.init.general]/11),
  which for a scalar performs no initialization and for a class calls
  its default constructor. -/
  | default
  /-- Value-initialization, `T()` or `T{}` for a class that is not an
  aggregate: zero-initialization unless the default constructor is
  user-provided, then default-initialization ([dcl.init.general]/8). -/
  | value
  /-- A scalar initialized from a constant, `T x = v;`. -/
  | scalar (v : Int)
  /-- Aggregate initialization from a braced list of constants, one per
  scalar leaf in order; the leaves not listed are value-initialized
  ([dcl.init.aggr]/4, /6). -/
  | braces (vs : List Int)
  deriving Repr, DecidableEq, Inhabited

attribute [std rule "dcl.init.general#11" "dcl.init.general#6"] Init.default
attribute [std rule "dcl.init.general#8"] Init.value
attribute [std rule "dcl.init.general#15"] Init.scalar
attribute [std rule "dcl.init.aggr#4" "dcl.init.aggr#6"] Init.braces

/-- The initializer of a reference: a glvalue, written with the pointers
and references the trace has named. Its value category is the
expression's, computed and not declared. -/
inductive RefInit where
  /-- `*p`: an lvalue ([expr.unary.op]/1). -/
  | lvalue (p : String)
  /-- `std::move(*p)`: an xvalue ([forward]/10). -/
  | xvalue (p : String)
  /-- `r`, an id-expression naming a reference: an lvalue whatever `r`
  was declared ([expr.prim.id.unqual]/12). -/
  | name (r : String)
  /-- `(*p).m`, or `std::move(*p).m` with `holder` an xvalue, for a
  member `m` of reference type: an lvalue either way ([expr.ref]/8). -/
  | member (p : String) (m : String) (holder : Cat := .lvalue)
  /-- `T{init}`, a prvalue: binding a reference to it materializes a
  temporary object ([conv.rval]/1, [class.temporary]/2). -/
  | prvalue (ty : Ty) (init : Init := .value)
  /-- `*p` where a reference to `T` is wanted and `*p` is a scalar of
  another type: the value is converted to a prvalue of type `T`, and
  the reference binds to the temporary materialized from it and not to
  `*p` ([dcl.init.ref]/5). -/
  | converted (p : String) (ty : Ty)
  /-- `e.m` for the element `i` of a class glvalue `e`: an lvalue when
  `e` is one and an xvalue otherwise ([expr.ref]/8). When `e` is a
  temporary expression so is this ([class.temporary]/6). -/
  | sub (e : RefInit) (i : Nat)
  /-- `e` converted to its direct base class `i`, the base subobject: an
  lvalue when `e` is one and an xvalue otherwise. When `e` is a
  temporary expression so is this ([class.temporary]/6). -/
  | base (e : RefInit) (i : Nat)
  /-- `static_cast<T>(e)` for a reference type `T` that binds `e`
  directly, a cast without a user-defined conversion: an lvalue for an
  lvalue reference and an xvalue for an rvalue reference
  ([expr.static.cast]/1, /5), designating what `e` does. When `e` is a
  temporary expression so is this ([class.temporary]/6). -/
  | cast (e : RefInit) (ty : Ty)
  /-- `T{init}` for an aggregate whose one member of reference type, `m`,
  is bound to `init`, a prvalue: binding a reference to it materializes
  a temporary, and the member's temporary lives as long as the
  aggregate (the note to [class.temporary]/6). The other elements are
  initialized from empty initializer lists. -/
  | aggregate (ty : Ty) (m : String) (init : RefInit)
  deriving Repr, DecidableEq, Inhabited

attribute [std rule "conv.rval#1" "class.temporary#2"] RefInit.prvalue
attribute [std rule "dcl.init.ref#5"] RefInit.converted
attribute [std rule "expr.ref#8" "class.temporary#6"] RefInit.sub
attribute [std rule "dcl.init.ref#5" "class.temporary#6"] RefInit.base
attribute [std rule "expr.static.cast#1" "expr.static.cast#5" "class.temporary#6"] RefInit.cast
attribute [std rule "dcl.init.aggr#5" "conv.rval#1" "class.temporary#6"] RefInit.aggregate
attribute [std rule "expr.unary.op#1"] RefInit.lvalue
attribute [std rule "forward#10"] RefInit.xvalue
attribute [std rule "expr.prim.id.unqual#12"] RefInit.name
attribute [std rule "expr.ref#8"] RefInit.member

/-- One operation of the abstract machine. Pointers and read values are
named; `x` is the name the operation binds. -/
inductive Op where
  /-- `T x init;` at block scope: automatic storage duration, erroneous
  bytes, or indeterminate ones with `[[indeterminate]]`; with `count`
  above one, `unsigned char x[count]`, the byte array that provides
  storage. -/
  | var (x : String) (ty : Ty) (init : Init := .default) (indeterminate : Bool := false)
      (count : Nat := 1)
  /-- `T x init;` at namespace scope: static storage duration, zero-
  initialized before its initialization. -/
  | staticVar (x : String) (ty : Ty) (init : Init := .default)
  /-- `void* x = malloc(size);`: dynamic storage, indeterminate bytes, an
  operation that implicitly creates objects. -/
  | malloc (x : String) (size : Nat)
  /-- `free(p);`: the storage is released. -/
  | free (p : String)
  /-- `T* x = new T init;`. -/
  | newObject (x : String) (ty : Ty) (init : Init := .default)
  /-- `delete p;`: the destructor, then the storage is released. -/
  | delete (p : String)
  /-- `T* x = ::new (at) T init;`, or `std::construct_at` for
  value-initialization: an object created in the storage `at` points
  into. -/
  | placementNew (x : String) (ty : Ty) (q : String) (init : Init := .default)
  /-- `p->~T();` or `std::destroy_at(p)`. -/
  | destroy (p : String)
  /-- `T* x = std::start_lifetime_as<T>(p);`. -/
  | startLifetimeAs (x : String) (ty : Ty) (p : String)
  /-- `std::start_lifetime(*p);`. -/
  | startLifetime (p : String)
  /-- `T* x = std::launder(p);`. -/
  | launder (x : String) (p : String)
  /-- `T* x = reinterpret_cast<T*>(p);`, or `static_cast<T*>` from a
  `void*`. -/
  | cast (x : String) (ty : Ty) (p : String)
  /-- `T* x = &var;`. -/
  | addr (x : String) (var : String)
  /-- `E* x = &p->e;` for the `i`th element, bases then members. -/
  | member (x : String) (p : String) (i : Nat)
  /-- `auto v = *p;`: the lvalue-to-rvalue conversion of a scalar. -/
  | read (v : String) (p : String)
  /-- `*p = n;`. -/
  | write (p : String) (n : Int)
  /-- `std::memcpy(dst, src, n);`. -/
  | memcpy (dst src : String) (n : Nat)
  /-- Bytes written into storage one at a time through `unsigned char`
  lvalues, by a loop or a `read` system call: not an operation that
  implicitly creates objects. -/
  | storeBytes (p : String) (bs : List Nat)
  /-- `T* x = now_init(p);`, P4222R3's unverified assertion that the
  memory `p` refers to has been initialized: the identity on the
  pointer, with no effect on any object (`Overload/Object/P4222.lean`). -/
  | nowInit (x : String) (p : String)
  /-- `T* x = nullptr;`. -/
  | nullPtr (x : String) (ty : Ty)
  /-- `T* x = *q;`: the lvalue-to-rvalue conversion of an object of
  pointer type. -/
  | loadPtr (x : String) (q : String)
  /-- `*q = x;` for an object of pointer type and a pointer `x`. -/
  | storePtr (q : String) (x : String)
  /-- `*dst = *src;` for two objects of one type: a scalar or a pointer
  is copied, a class is copied memberwise by its implicitly-defined copy
  assignment operator ([class.copy.assign]/12). -/
  | assign (dst src : String)
  /-- `T& r = init;` or `T&& r = init;` at block scope: a reference, and
  no object. -/
  | ref (r : String) (ty : Ty) (init : RefInit)
  /-- `T* x = &r;`: the address of what the reference `r` refers to.
  Every use of a reference is a use of its referent ([expr.type]/1), so
  this is the one operation a trace needs to use one. -/
  | useRef (x : String) (r : String)
  /-- `T x{inits};` for an aggregate with members of reference type:
  each is bound to its initializer, by name and in declaration order,
  and every other element is initialized from an empty initializer
  list. -/
  | varRefs (x : String) (ty : Ty) (inits : List (String × RefInit)) (paren : Bool := false)
  /-- `T* x = new T{inits};` for the same aggregate. -/
  | newRefs (x : String) (ty : Ty) (inits : List (String × RefInit))
  /-- `T{init}` materialized as a temporary object where no reference
  declared here binds it: an argument for a reference parameter of a
  function the model does not define, or the operand of `std::move`.
  `x` points to it. It is destroyed at the end of the full-expression
  ([class.temporary]/4). -/
  | temporary (x : String) (ty : Ty) (init : Init := .value)
  /-- `;`: the full-expression ends, and the temporary objects created
  in it and not extended are destroyed, in reverse order of creation
  ([class.temporary]/4, [intro.execution]/5). -/
  | endFullExpression
  /-- `U* x = &(*p).m;` for a member `m` of reference type: the address
  of what it refers to. -/
  | refMember (x : String) (p : String) (m : String) (holder : Cat := .lvalue)
  /-- `x = f(args);`: a call of the function `f` of the model with
  pointer arguments, binding `x` to the pointer it returns, if any. The
  body runs in its own block with its own names, on the caller's
  objects. `refs` initializes the callee's reference parameters; a
  function that returns a reference gives `x` the address of what it
  refers to. -/
  | call (x : Option String) (f : String) (args : List String) (refs : List RefInit := [])
  /-- `auto&& r = init;`, the reference a range-based `for` declares for
  its for-range-initializer, in the block that is the statement
  ([stmt.ranged]/1). Every temporary of the initializer's
  full-expression persists for the lifetime of `r`, bound to it or not
  ([class.temporary]/7). -/
  | forRange (r : String) (ty : Ty) (init : RefInit)
  /-- `auto&& [v₀, v₁, …] = init;` with `ty` the type of the reference
  `e` it declares ([dcl.struct.bind]/1): `vᵢ` names the element `i` of
  what `e` refers to, a class with no bases ([dcl.struct.bind]/8). The
  temporaries of the declaration not bound to `e` are destroyed at its
  end ([class.temporary]/10). -/
  | structuredBinding (e : String) (ty : Ty) (init : RefInit) (names : List String)
  /-- `std::initializer_list<E> x = {vs};` at block scope, with `ty` the
  `initializer_list`, a class holding a pointer and a length, and
  `backing` its backing array, a class with one member per element
  ([dcl.init.list]/5). The array is extended to the lifetime of `x`
  ([dcl.init.list]/6). -/
  | initList (x : String) (ty : Ty) (backing : Ty) (vs : List Int)
  /-- `return {vs};` in a function returning `std::initializer_list<E>`,
  initializing the result object `*q` from a braced list: the backing
  array is a temporary of the return statement's full-expression, which
  ends here ([stmt.return]/5). -/
  | returnList (q : String) (backing : Ty) (vs : List Int)
  /-- `*p += k;` for an object of integer type: the value read, `k` added,
  and the sum written back, the object accessed twice and `p` evaluated
  once ([expr.assign]/6). As for `write`, the sum is not checked to be
  representable. -/
  | addTo (p : String) (k : Int)
  /-- `if (v == 0) op`: the operation runs when the value read into `v`
  is zero, and nothing happens otherwise ([stmt.if]/1). The one
  conditional of the machine; it guards a single operation. -/
  | ifZero (v : String) (op : Op)
  /-- `{`: a block begins. -/
  | beginBlock
  /-- `}`: the block's automatic objects are destroyed in reverse order
  of creation and their storage released. -/
  | endBlock
  deriving Repr, DecidableEq, Inhabited

attribute [std rule "dcl.init.ref#1" "dcl.init.ref#2" "dcl.ref#4"] Op.ref
attribute [std rule "expr.type#1" "dcl.ref#5"] Op.useRef
attribute [std rule "dcl.init.aggr#5" "dcl.init.aggr#6"] Op.varRefs Op.newRefs
attribute [std rule "class.temporary#1" "class.temporary#4" "conv.rval#1"] Op.temporary
attribute [std rule "class.temporary#4" "intro.execution#5"] Op.endFullExpression
attribute [std rule "expr.ref#8"] Op.refMember
attribute [std rule "basic.stc.auto#1" "dcl.attr.indet#1" "basic.indet#1"] Op.var
attribute [std rule "basic.stc.static#1" "basic.start.static#2"] Op.staticVar
attribute [std rule "intro.object#16" "basic.indet#1"] Op.malloc Op.newObject
attribute [std rule "basic.stc.dynamic.deallocation#5"] Op.free
attribute [std rule "expr.delete#5" "basic.stc.dynamic.deallocation#5"] Op.delete
attribute [std rule "basic.life#2" "intro.object#2"] Op.placementNew
attribute [std rule "class.dtor#16" "class.dtor#18" "expr.call#4"] Op.destroy
attribute [std rule "obj.lifetime#3" "obj.lifetime#4" "obj.lifetime#5"] Op.startLifetimeAs
attribute [std rule "obj.lifetime#1" "obj.lifetime#2"] Op.startLifetime
attribute [std rule "ptr.launder#1" "ptr.launder#2" "ptr.launder#3"] Op.launder
attribute [std rule "expr.static.cast#12" "expr.reinterpret.cast#7"] Op.cast
attribute [std rule "basic.life#7"] Op.member
attribute [std rule "conv.lval#1"] Op.read
attribute [std rule "basic.lval#10"] Op.write
attribute [std rule "cstring.syn#3"] Op.memcpy
attribute [std rule "basic.compound#3"] Op.nullPtr
attribute [std rule "conv.lval#1" "basic.compound#3"] Op.loadPtr
attribute [std rule "basic.lval#10"] Op.storePtr
attribute [std rule "class.copy.assign#12"] Op.assign
attribute [std rule "basic.stc.auto#1" "class.dtor#14"] Op.endBlock
attribute [std rule "stmt.ranged#1" "class.temporary#7"] Op.forRange
attribute [std rule "dcl.struct.bind#1" "dcl.struct.bind#8" "class.temporary#10"] Op.structuredBinding
attribute [std rule "dcl.init.list#5" "dcl.init.list#6"] Op.initList
attribute [std rule "dcl.init.list#5" "stmt.return#2" "stmt.return#5"] Op.returnList
attribute [std rule "expr.assign#6.sentence-1"] Op.addTo
attribute [std rule "stmt.if#1.sentence-1"] Op.ifZero

/-- A program of the object model: a trace. -/
abbrev Trace := List Op

/-- A function of the object model: its pointer parameters, each a
pointer variable of the body with its pointee type, its body as a trace,
and the pointer variable it returns, if any. A call runs the callee on
the caller's objects with its own names (`Op.call`). -/
structure FunDef where
  name : String
  params : List (String × Ty) := []
  body : Trace := []
  ret : Option String := none
  /-- The reference parameters, by name, with their declared types. -/
  refParams : List (String × Ty) := []
  /-- For a function that returns a reference: the return type and the
  operand of its return statement. -/
  retRef : Option (Ty × RefInit) := none
  deriving Repr, DecidableEq, Inhabited


/-- What a mem-initializer gives an element: an initializer with
constants, or the value of another element of the same object, as `a(b)`
does ([class.base.init]/17). -/
inductive MemInit where
  | value (v : Init)
  | fromMember (j : Nat)
  deriving Repr, DecidableEq, Inhabited

attribute [std rule "class.base.init#12" "dcl.init.general#15"] MemInit.value
attribute [std rule "class.base.init#17" "basic.life#8"] MemInit.fromMember

/-- A user-provided default constructor with a body: the mem-initializers
by element index, bases then members, and the body as a trace in which
the pointer variable `this` points to the object under construction. The
elements are initialized in declaration order whatever order the list is
written in ([class.base.init]/15), each from its mem-initializer, else by
default-initialization; then the body runs. -/
structure CtorDef where
  cls : Ty
  memInits : List (Nat × MemInit) := []
  /-- The mem-initializers of the members of reference type, by name.
  `this` points to the object under construction. -/
  refInits : List (String × RefInit) := []
  body : Trace := []
  deriving Repr, DecidableEq, Inhabited

/-- A user-provided destructor with a body: the body as a trace in which
the pointer variable `this` points to the object being destroyed. The
body runs first; then the members are destroyed in reverse order of
declaration, then the bases ([class.dtor]/13). -/
structure DtorDef where
  cls : Ty
  body : Trace := []
  deriving Repr, DecidableEq, Inhabited

end Overload.Object
