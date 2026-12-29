-- Overload/Object/Reference.lean                                     -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Types

/-!
# References: value categories and the special cases

A reference is not an object ([dcl.ref]/4). In the machine it is a
binding, an entry of the state and nothing in storage
(`decisions.md#reference-representation`). This module has what the
language says of references before any state: the value category of an
expression that names one, which initializers a reference binds to, and
the list of rules about references that follow from no account of what a
reference is (`decisions.md#reference-special-cases`). Each of those is a
constructor of `Special`, cited on its own, and a run records the ones it
used in `State.specials`.
-/

namespace Overload.Object

/-- The value category of an expression ([basic.lval]/1). -/
inductive Cat where
  | lvalue | xvalue | prvalue
  deriving Repr, DecidableEq, Inhabited

attribute [std rule "basic.lval#1"] Cat.lvalue Cat.xvalue Cat.prvalue

/-- A rule about references that is a case of its own: it follows from no
account of what a reference is. -/
@[specification]
inductive Special where
  /-- A temporary bound to a reference persists for the lifetime of the
  reference. -/
  | lifetimeExtension
  /-- Except one bound to a reference parameter, which persists until
  the end of the full-expression containing the call. -/
  | parameterException
  /-- Except one bound to a reference element of an aggregate
  initialized from a parenthesized expression-list. -/
  | parenthesizedAggregateException
  /-- Except one bound to a reference in a new-initializer. -/
  | newInitializerException
  /-- A temporary bound to a reference member in a mem-initializer is
  ill-formed. -/
  | memInitializerTemporary
  /-- And so is one bound from a default member initializer. -/
  | defaultMemberInitializerTemporary
  /-- A return statement that binds the returned reference to a
  temporary is ill-formed. -/
  | returnedTemporary
  /-- A reference to a reference, formed through a typedef-name or a
  decltype-specifier, collapses. -/
  | collapsing
  /-- An id-expression naming a variable of rvalue reference type is an
  lvalue. -/
  | namedRvalueIsLvalue
  /-- A member of reference type reads as an lvalue whatever the value
  category of its holder. -/
  | referenceMemberIsLvalue
  /-- A member of reference type deletes the defaulted assignment
  operators of its class. -/
  | referenceMemberDeletesAssignment
  /-- A reference bound to an initializer it cannot bind directly refers
  to a temporary made from it, and not to the initializer: a reference to
  const or an rvalue reference bound to an expression of another type, or
  a reference to const bound to a bit-field. -/
  | convertedTemporary
  /-- An id-expression that is the operand of a return statement and
  names an implicitly movable entity is an xvalue: the one place a name
  gives. -/
  | implicitMove
  /-- An rvalue reference to a cv-unqualified template parameter deduces
  an lvalue reference from an lvalue argument, and in partial ordering a
  template taking an lvalue reference is the more specialized. -/
  | forwardingReference
  /-- A temporary created in the for-range-initializer of a range-based
  `for` persists for the lifetime of the reference the initializer
  initializes, whether or not that reference is bound to it. -/
  | forRangeInitializer
  /-- A temporary created in a structured binding declaration and not
  bound to its reference is destroyed at the end of the declaration. -/
  | structuredBindingTemporaries
  /-- Initializing an `initializer_list` object from its backing array
  extends the array exactly as binding a reference to a temporary
  would. -/
  | backingArray
  /-- A temporary created in an element of an enumerating expansion
  statement, or in the expansion-initializer of an iterating or
  destructuring one, persists for the lifetime of the reference that
  element or initializer initializes. -/
  | expansionStatementTemporaries
  /-- Binding a reference through a glvalue that designates no object of
  a type it may access is undefined, though nothing reads it; forming a
  pointer the same way is not. -/
  | undefinedBinding
  /-- `sizeof`, `alignof` and `typeid` of a reference type answer for the
  referenced type, while a member of that type takes a pointer's size and
  alignment. -/
  | referenceTypeMeasuresReferent
  /-- A reference captured by reference names its referent, so the
  closure stays valid after the captured reference's lifetime ends. -/
  | capturedReferenceNamesReferent
  /-- A class with a member of reference type is not standard-layout,
  though the member is laid out as a pointer. -/
  | referenceMemberNotStandardLayout
  /-- A member of reference type with no default member initializer
  deletes the defaulted default constructor, and an aggregate must
  initialize it, where a const pointer member is value-initialized. -/
  | referenceMemberDeletesDefaultConstructor
  /-- A class whose only member is a reference is trivially copyable, so
  copying its bytes changes what the member refers to, which no
  operation of the language may do. -/
  | referenceMemberTriviallyCopyable
  deriving Repr, DecidableEq, Inhabited

attribute [std rule "class.temporary#6"] Special.lifetimeExtension Special.parameterException
  Special.parenthesizedAggregateException Special.newInitializerException
attribute [std rule "class.base.init#8"] Special.memInitializerTemporary
attribute [std rule "class.base.init#13"] Special.defaultMemberInitializerTemporary
attribute [std rule "stmt.return#6"] Special.returnedTemporary
attribute [std rule "dcl.ref#7"] Special.collapsing
attribute [std rule "expr.prim.id.unqual#12"] Special.namedRvalueIsLvalue
attribute [std rule "expr.ref#8"] Special.referenceMemberIsLvalue
attribute [std rule "class.copy.assign#7"] Special.referenceMemberDeletesAssignment
attribute [std rule "dcl.init.ref#5" "class.bit#3.sentence-2"] Special.convertedTemporary
attribute [std rule "expr.prim.id.unqual#12" "expr.prim.id.unqual#15"] Special.implicitMove
attribute [std rule "temp.deduct.call#3" "dcl.ref#7" "temp.deduct.partial#9"] Special.forwardingReference
attribute [std rule "class.temporary#7"] Special.forRangeInitializer
attribute [std rule "class.temporary#10"] Special.structuredBindingTemporaries
attribute [std rule "dcl.init.list#6"] Special.backingArray
attribute [std rule "class.temporary#8" "class.temporary#9"] Special.expansionStatementTemporaries
attribute [std rule "dcl.ref#6"] Special.undefinedBinding
attribute [std rule "expr.sizeof#2.sentence-1" "expr.alignof#3.sentence-1" "expr.typeid#6.sentence-2"
  "class.mem.general#7"] Special.referenceTypeMeasuresReferent
attribute [std rule "expr.prim.lambda.capture#13.sentence-1"] Special.capturedReferenceNamesReferent
attribute [std rule "class.prop#2" "class.mem.general#7"] Special.referenceMemberNotStandardLayout
attribute [std rule "class.default.ctor#2" "dcl.init.aggr#6"] Special.referenceMemberDeletesDefaultConstructor
attribute [std rule "class.prop#1" "basic.types.trivial#4" "dcl.init.ref#2.sentence-1"]
  Special.referenceMemberTriviallyCopyable

/-- Where a reference is bound. The site decides what becomes of a
temporary the reference binds to ([class.temporary]/6): nothing else
about the reference or the temporary does. -/
inductive Site where
  /-- The declaration of a reference variable. -/
  | variable
  /-- A reference element of an aggregate initialized from a braced
  list, in a definition. -/
  | bracedAggregate
  /-- The same element, initialized from a parenthesized
  expression-list. -/
  | parenthesizedAggregate
  /-- A reference parameter in a function call. -/
  | parameter
  /-- A reference in a new-initializer. -/
  | newInitializer
  /-- A reference member in a mem-initializer. -/
  | memInitializer
  /-- A reference member initialized from its default member
  initializer by a constructor. -/
  | defaultMemberInitializer
  /-- The reference a function returns, in its return statement. -/
  | returned
  /-- A reference element of a temporary aggregate initialized from a
  braced list. The reference lives as long as the temporary that holds
  it, and so does what it extends. -/
  | temporaryAggregate
  /-- The reference a range-based `for` declares for its
  for-range-initializer, `auto&& range = init;`. -/
  | forRange
  /-- The reference a structured binding declaration with a
  ref-qualifier declares for its initializer, `auto&& e = init;`. -/
  | structuredBinding
  deriving Repr, DecidableEq, Inhabited

attribute [std rule "class.temporary#6"] Site.variable Site.bracedAggregate Site.parenthesizedAggregate
  Site.parameter Site.newInitializer
attribute [std rule "class.base.init#8"] Site.memInitializer
attribute [std rule "class.base.init#13"] Site.defaultMemberInitializer
attribute [std rule "stmt.return#6"] Site.returned
attribute [std rule "class.temporary#6" "basic.life#3"] Site.temporaryAggregate
attribute [std rule "class.temporary#7" "stmt.ranged#1"] Site.forRange
attribute [std rule "class.temporary#6" "dcl.struct.bind#1"] Site.structuredBinding

/-- What becomes of a temporary a reference binds to. -/
inductive Fate where
  /-- It persists for the lifetime of the reference. -/
  | extended
  /-- It persists for the lifetime of the reference, which is that of the
  temporary holding it: it is extended when its holder is, and destroyed
  with its holder when it is not. -/
  | withHolder
  /-- It is destroyed at the end of the full-expression, the reference
  outliving it or not. -/
  | fullExpression (exception : Special)
  /-- The binding is ill-formed. -/
  | illFormed (rule : Special)
  deriving Repr, DecidableEq, Inhabited

/-- The fate of a temporary bound at a site ([class.temporary]/6 with
its three exceptions and its note on reference members, /7 and /10,
[class.base.init]/8 and /13, [stmt.return]/6). -/
@[std rule "class.temporary#6" "class.temporary#7" "class.temporary#10" "class.base.init#8" "class.base.init#13"
  "stmt.return#6"]
def Site.fate : Site → Fate
  | .variable | .bracedAggregate | .forRange | .structuredBinding => .extended
  | .temporaryAggregate => .withHolder
  | .parenthesizedAggregate => .fullExpression .parenthesizedAggregateException
  | .parameter => .fullExpression .parameterException
  | .newInitializer => .fullExpression .newInitializerException
  | .memInitializer => .illFormed .memInitializerTemporary
  | .defaultMemberInitializer => .illFormed .defaultMemberInitializerTemporary
  | .returned => .illFormed .returnedTemporary

namespace Reference

/-- The value category of a class member access `E1.E2` for a non-static
data member ([expr.ref]/8): an lvalue when `E2` is declared with
reference type, whatever `E1` is; otherwise an lvalue when `E1` is one
and an xvalue when it is not. -/
@[std rule "expr.ref#8"]
def memberAccess (holder : Cat) (member : Ty) : Cat :=
  if member.isRef then .lvalue
  else if holder == .lvalue then .lvalue else .xvalue

/-- The type of `E1.E2` ([expr.ref]/8): for a reference member the type
referred to, with nothing taken from `E1`; otherwise the member's type
with the cv-qualification of `E1` added. -/
@[std rule "expr.ref#8"]
def memberAccessType (holderConst : Bool) (member : Ty) : Ty :=
  if member.isRef then member.referred
  else if holderConst && !member.isConst then .const member else member

/-- The value category of `static_cast<T>(v)` for a reference type `T`
([expr.static.cast]/1): an lvalue for an lvalue reference and an xvalue
for an rvalue reference to an object type. -/
@[std rule "expr.static.cast#1"]
def castCategory (ty : Ty) : Cat :=
  match ty with
  | .lref _ => .lvalue
  | _ => .xvalue

/-- The value category of an id-expression naming a variable
([expr.prim.id.unqual]/12): an lvalue, of whatever type the variable is
declared, unless the expression is move-eligible, when it is an xvalue. -/
@[std rule "expr.prim.id.unqual#12"]
def idExpression (moveEligible : Bool) : Cat :=
  if moveEligible then .xvalue else .lvalue

/-- Is an id-expression move-eligible ([expr.prim.id.unqual]/15)? It
names an implicitly movable entity, an automatic variable that is an
object or an rvalue reference, and it is the operand of a return
statement. An lvalue reference is not implicitly movable. -/
@[std rule "expr.prim.id.unqual#15"]
def moveEligible (declared : Ty) (automatic returnOperand : Bool) : Bool :=
  automatic && returnOperand && (match declared with | .lref _ => false | _ => true)

/-- May a reference of type `ref` bind directly to a glvalue of category
`c` and type `t` ([dcl.init.ref]/5)? An lvalue reference to a non-const
type binds an lvalue; an lvalue reference to const binds any glvalue; an
rvalue reference binds no lvalue. The types must be reference-compatible
([dcl.init.ref]/4), which here is the same type with const added at
most: a binding that needs a conversion makes a temporary, and is not
direct. -/
@[std rule "dcl.init.ref#5" "dcl.init.ref#4"]
def bindsDirectly (ref : Ty) (c : Cat) (t : Ty) : Bool :=
  let compatible (target : Ty) : Bool := target == t || target == .const t
  match ref with
  | .lref (.const u) => c != .prvalue && compatible (.const u)
  | .lref u => c == .lvalue && compatible u
  | .rref u => c == .xvalue && compatible u
  | _ => false

/-- A member of rvalue reference type reads as an lvalue through every
holder: the language supplies no read that gives. -/
@[std theorem "expr.ref#8"]
theorem named_rvalue_reads_lvalue (holder : Cat) (x : Ty) : memberAccess holder (.rref x) = .lvalue := rfl

/-- And so does a member of lvalue reference type. -/
@[std theorem "expr.ref#8"]
theorem reference_member_reads_lvalue (holder : Cat) (x : Ty) : memberAccess holder (.lref x) = .lvalue := rfl

/-- A reference member's read takes nothing from its holder: not the
category and not the const. -/
@[std theorem "expr.ref#8"]
theorem reference_member_ignores_holder (h₁ h₂ : Cat) (c₁ c₂ : Bool) (t : Ty) (hr : t.isRef = true) :
    memberAccess h₁ t = memberAccess h₂ t ∧ memberAccessType c₁ t = memberAccessType c₂ t := by
  simp [memberAccess, memberAccessType, hr]

/-- A member that is not a reference follows its holder: an rvalue
holder gives an xvalue. That is the read an owned alternative has and a
lent one lacks. -/
@[std theorem "expr.ref#8"]
theorem object_member_follows_holder (t : Ty) (hr : t.isRef = false) :
    memberAccess .lvalue t = .lvalue ∧ memberAccess .xvalue t = .xvalue ∧ memberAccess .prvalue t = .xvalue := by
  simp [memberAccess, hr]

/-- A variable of rvalue reference type, named, is an lvalue, and so
does not bind to another rvalue reference. -/
@[std theorem "expr.prim.id.unqual#12" "dcl.init.ref#5"]
theorem named_rvalue_does_not_bind_rvalue (x : Ty) :
    idExpression false = .lvalue ∧ bindsDirectly (.rref x) (idExpression false) x = false := by
  simp [idExpression, bindsDirectly]

/-- As the operand of a return statement the same name is an xvalue: the
one place a name gives. An lvalue reference is not moved from even
there. -/
@[std theorem "expr.prim.id.unqual#15"]
theorem return_by_name_gives (x : Ty) :
    idExpression (moveEligible (.rref x) true true) = .xvalue ∧
    idExpression (moveEligible (.rref x) true false) = .lvalue ∧
    idExpression (moveEligible (.lref x) true true) = .lvalue := by
  simp [idExpression, moveEligible]

/-- Reference collapsing: an lvalue reference on either side wins, and
only an rvalue reference to an rvalue reference stays one. -/
@[std theorem "dcl.ref#7"]
theorem collapse_table (t : Ty) :
    Ty.collapse (.lref (.lref t)) = .lref t ∧ Ty.collapse (.lref (.rref t)) = .lref t ∧
    Ty.collapse (.rref (.lref t)) = .lref t ∧ Ty.collapse (.rref (.rref t)) = .rref t := by
  simp [Ty.collapse]

/-- Of the eleven sites a reference is bound at, four extend the
lifetime of a temporary, one ties it to the temporary holding the
reference, three leave it to the full-expression, and three make the
binding ill-formed. The declared type of the reference is no part of
it. -/
@[std theorem "class.temporary#6" "class.temporary#7"]
theorem fates :
    [Site.variable, .bracedAggregate, .forRange, .structuredBinding, .temporaryAggregate,
      .parenthesizedAggregate, .parameter, .newInitializer, .memInitializer, .defaultMemberInitializer,
      .returned].map Site.fate =
    [.extended, .extended, .extended, .extended, .withHolder, .fullExpression .parenthesizedAggregateException,
      .fullExpression .parameterException, .fullExpression .newInitializerException,
      .illFormed .memInitializerTemporary, .illFormed .defaultMemberInitializerTemporary,
      .illFormed .returnedTemporary] := rfl

end Reference

end Overload.Object
