-- Overload/Lending.lean                                              -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Lending.Owning
import Overload.Lending.Warrant
import Overload.Lending.EveryRun
import Overload.Lending.Shared
import Overload.Lending.Sum
import Overload.Lending.Proxy
import Overload.Lending.Ledger
import Overload.Lending.LoanTerm
import Overload.Lending.Resource

/-!
# The lending side

Owning, lending and what a lender warrants: `Overload.Lending.*`. None of
it is the Standard's. It imports the Standard side and nothing on the
Standard side imports it; `#check_layering` fails the build otherwise
(`docs/decisions.md#lending-side`). `docs/plan.md` phase 17 is the
charter, and phase 18 adds the shared owner (`Overload.Lending.Shared`),
the books computed from a run, and the warrant's first fact over every
run of a grammar (`Overload.Lending.EveryRun`). A sum with one lent and
one owned alternative cannot declare (`Overload.Lending.Sum`,
`docs/decisions.md#lending-declaration`).

`Overload.Lending.Ledger` is kept apart within it: a reading of slides,
which no other module imports but `Overload.Lending.LoanTerm`, the books
computed from a run, which no other module imports in turn
(`docs/decisions.md#loan-ledger`, `docs/decisions.md#loan-term`).

`Overload.Lending.Resource` is a second set of books, for a name for a
resource and a debt to it. It is a proposal, it imports nothing, and
nothing imports it (`docs/decisions.md#resource-books`).
-/
