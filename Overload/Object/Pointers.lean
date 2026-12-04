-- Overload/Object/Pointers.lean                                      -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Object.Destruction

/-!
# Pointers held by objects

An object of pointer type holds one of the four pointer values
([basic.compound]/3). The value is kept beside the object's bytes and not
encoded in them (`decisions.md#pointer-members`): `Machine.hold` records
it at the object's address and leaves the bytes indeterminate. A class
with a member of pointer type is then an ordinary class of the fragment:
its implicit copy carries the value, and its destructor body can read it.

The classes here are the two shapes the lending side sets against each
other. `Handle` holds a pointer and has no destructor of its own.
`Owner` holds the same member and deletes through it. `give` is a move
written out: it copies the pointer and nulls the source.

What the model does not do: a pointer's bytes read as indeterminate, where
the Standard gives them a valid representation, and bytes written over a
pointer destroy its value. No theorem here inspects them.
-/

namespace Overload.Object.Pointers

open Machine

def int : Ty := .named "int"
def pint : Ty := .ptr int
def cHandle : Ty := .named "Handle"
def cOwner : Ty := .named "Owner"
def cWrap : Ty := .named "Outer"
def cHolder : Ty := .named "Holder"

/-- `struct Handle { int* p; };`
`struct Owner { ~Owner() { delete p; } int* p; };`
`struct Outer { Owner o; };`
`struct Holder { Handle h; };`
`void give(Owner* dst, Owner* src) { dst->p = src->p; src->p = nullptr; }` -/
def model : Model :=
  { program :=
      [ .class "Handle", .member cHandle { name := "p", ty := pint }
      , .class "Owner", .special cOwner { kind := .dtor }, .member cOwner { name := "p", ty := pint }
      , .class "Outer", .member cWrap { name := "o", ty := cOwner }
      , .class "Holder", .member cHolder { name := "h", ty := cHandle } ]
    dtors := [ { cls := cOwner, body := [.member "pp" "this" 0, .loadPtr "q" "pp", .delete "q"] } ]
    functions :=
      [ { name := "give", params := [("dst", cOwner), ("src", cOwner)]
          body := [ .member "dp" "dst" 0, .member "sp" "src" 0, .loadPtr "v" "sp", .storePtr "dp" "v"
                  , .nullPtr "n" int, .storePtr "sp" "n" ] } ] }

/-- `int* x = new int(v);` -/
def fresh (x : String) (v : Int) : Trace := [.newObject x int (.scalar v)]

/-- An object `name` of class `c`, value-initialized, whose pointer member
is then set to `x`: `c name{}; name.p = x;`, leaving `&name` in
`name ++ "_"` and `&name.p` in `name ++ "_p"`. -/
def holding (c : Ty) (name x : String) : Trace :=
  [.var name c .value, .addr (name ++ "_") name, .member (name ++ "_p") (name ++ "_") 0,
   .storePtr (name ++ "_p") x]

/-- Read through the pointer an object holds: `auto v = *name.p;`. -/
def readVia (name v : String) : Trace := [.loadPtr (name ++ "_q") (name ++ "_p"), .read v (name ++ "_q")]

/-- The value a run read, by name. -/
def value (b : Behavior State) (v : String) : Option Value := b.state?.bind (·.val? v)

/-! ## The value an object of pointer type holds -/

/-- A stored pointer is the pointer loaded: `h.p = x; *h.p` reads what
`x` points to. -/
@[std theorem "conv.lval#3" "basic.compound#3"]
theorem stored_pointer_loads :
    value (run model (fresh "x" 7 ++ holding cHandle "h" "x" ++ readVia "h" "v")) "v" = some (.int 7) := by decide

/-- Zero-initialization gives the null pointer value, and indirection
through it is undefined. -/
@[std theorem "dcl.init.general#5" "basic.compound#3"]
theorem value_initialized_is_null :
    run model [.var "h" cHandle .value, .addr "h_" "h", .member "h_p" "h_" 0, .loadPtr "q" "h_p", .read "v" "q"] =
      .undefined .nullPointer := by decide

/-- A pointer never given a value is erroneous to read from automatic
storage, and indeterminate, so undefined, from dynamic storage. -/
@[std theorem "basic.indet#2"]
theorem uninitialized_pointer :
    (run model [.var "h" cHandle, .addr "h_" "h", .member "h_p" "h_" 0, .loadPtr "q" "h_p"]).isErroneous = true ∧
    run model [.newObject "h_" cHandle, .member "h_p" "h_" 0, .loadPtr "q" "h_p"] =
      .undefined .indeterminateValue := by decide

/-- Releasing storage invalidates the pointer values objects hold into
it, as it does the program's pointer variables. -/
@[std theorem "basic.compound#3" "basic.stc.dynamic.deallocation#5"]
theorem release_invalidates_held :
    run model (fresh "x" 7 ++ holding cHandle "h" "x" ++ [.delete "x"] ++ readVia "h" "v") =
      .undefined .invalidPointer := by decide

/-! ## Copying -/

/-- The implicit copy of a class copies the pointer it holds: after
`h2 = h1`, both read the same object, and a write through one is seen
through the other. -/
@[std theorem "class.copy.assign#12"]
theorem copy_carries_pointer :
    value (run model (fresh "x" 7 ++ holding cHandle "h1" "x" ++
      [.var "h2" cHandle .value, .addr "h2_" "h2", .member "h2_p" "h2_" 0, .assign "h2_" "h1_"] ++
      [.loadPtr "w" "h1_p", .write "w" 9] ++ readVia "h2" "v")) "v" = some (.int 9) := by decide

/-- `memcpy` of a trivially copyable class carries it too. -/
@[std theorem "cstring.syn#3"]
theorem memcpy_carries_pointer :
    value (run model (fresh "x" 7 ++ holding cHandle "h1" "x" ++
      [.var "h2" cHandle .value, .addr "h2_" "h2", .member "h2_p" "h2_" 0, .memcpy "h2_" "h1_" 8] ++
      readVia "h2" "v")) "v" = some (.int 7) := by decide

/-- Assignment rebinds a class that holds a pointer: `h1 = h2` leaves the
object `h1` pointed to unchanged and `h1` pointing to the other. -/
@[std theorem "class.copy.assign#12"]
theorem assignment_rebinds :
    let t := fresh "x" 7 ++ fresh "y" 8 ++ holding cHandle "h1" "x" ++ holding cHandle "h2" "y" ++
      [.assign "h1_" "h2_"] ++ readVia "h1" "v" ++ [.read "u" "x"]
    value (run model t) "v" = some (.int 8) ∧ value (run model t) "u" = some (.int 7) := by decide

/-! ## A destructor that deletes through its member -/

/-- `Owner o; o.p = x;` and the block ends: the destructor deletes the
`int`, and the caller's pointer to it is then invalid. -/
@[std theorem "class.dtor#13" "expr.delete#5"]
theorem owner_deletes :
    run model (fresh "x" 7 ++ [.beginBlock] ++ holding cOwner "o" "x" ++ [.endBlock, .read "v" "x"]) =
      .undefined .outsideLifetime := by decide

/-- A `Handle` in the same place deletes nothing: the read after its
block is defined. -/
theorem handle_deletes_nothing :
    value (run model (fresh "x" 7 ++ [.beginBlock] ++ holding cHandle "h" "x" ++ [.endBlock, .read "v" "x"])) "v" =
      some (.int 7) := by decide

/-- The implicit copy of `Owner` copies the pointer, and both destructors
delete it: the second is undefined. -/
@[std theorem "class.copy.assign#12" "class.dtor#13"]
theorem copied_owner_deletes_twice :
    (run model (fresh "x" 7 ++ [.beginBlock] ++ holding cOwner "a" "x" ++
      [.var "b" cOwner .value, .addr "b_" "b", .assign "b_" "a_", .endBlock])).isUndefined = true := by decide

/-- `give` moves the pointer and nulls the source, so each object is
destroyed once and the `int` deleted once. -/
theorem give_then_both_destroyed :
    (run model (fresh "x" 7 ++ [.beginBlock] ++ holding cOwner "a" "x" ++
      [.var "b" cOwner .value, .addr "b_" "b", .call none "give" ["b_", "a_"], .endBlock])).isDefined = true := by
  decide

end Overload.Object.Pointers
