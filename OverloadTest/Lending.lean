-- OverloadTest/Lending.lean                                          -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Lending

/-! `#guard` tests for the lending side. -/

namespace OverloadTest.Lending

open Overload Overload.Object Overload.Lending Overload.Lending.Warrant

private def int : Ty := .named "int"

-- The read the language supplies, spelled out for the three kinds of member.
#guard (Read.supplied int).lvalue == .lref int && (Read.supplied int).constLvalue == .lref (.const int)
#guard (Read.supplied int).rvalue == .rref int && (Read.supplied int).constRvalue == .rref (.const int)
#guard Read.supplied (.lref int) == Read.handle int
#guard Read.supplied (.rref int) == Read.handle int
#guard Read.supplied (.lref (.const int)) == Read.handle (.const int)
-- A const member moves as a copy: an rvalue holder yields `const T&&`, which gives nothing.
#guard !(Read.supplied (.const int)).gives && !(Read.supplied (.const int)).readsLvalue
-- Each way a hold ends, for each wrapper.
#guard [End.destroyed, .assigned, .movedFrom].map (outlivesOn handle) == [true, true, true]
#guard [End.destroyed, .assigned, .movedFrom].map (outlivesOn owner) == [false, true, true]
#guard [End.destroyed, .assigned, .movedFrom].map (outlivesOn box) == [false, false, false]
-- A claim is for one type.
#guard declared [(warrant, [Pointers.cHandle])] Pointers.cHandle && !declared [(warrant, [Pointers.cHandle])] cBox

end OverloadTest.Lending
