/*
 @licstart  The following is the entire license notice for the JavaScript code in this file.

 The MIT License (MIT)

 Copyright (C) 1997-2020 by Dimitri van Heesch

 Permission is hereby granted, free of charge, to any person obtaining a copy of this software
 and associated documentation files (the "Software"), to deal in the Software without restriction,
 including without limitation the rights to use, copy, modify, merge, publish, distribute,
 sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is
 furnished to do so, subject to the following conditions:

 The above copyright notice and this permission notice shall be included in all copies or
 substantial portions of the Software.

 THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
 BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
 NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
 DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
 OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

 @licend  The above is the entire license notice for the JavaScript code in this file
*/
var NAVTREE =
[
  [ "overload", "index.html", [
    [ "Citation index", "md_docs_citations.html", [
      [ "What rests on each sentence", "md_docs_citations.html#autotoc_md1", null ],
      [ "In scope, no counterpart yet", "md_docs_citations.html#autotoc_md2", null ],
      [ "Assumptions", "md_docs_citations.html#autotoc_md3", null ]
    ] ],
    [ "Decision log", "md_docs_decisions.html", [
      [ "draft-pin", "md_docs_decisions.html#autotoc_md6", null ],
      [ "spec-style", "md_docs_decisions.html#autotoc_md8", null ],
      [ "library-dependency", "md_docs_decisions.html#autotoc_md10", null ],
      [ "expression-depth", "md_docs_decisions.html#autotoc_md12", null ],
      [ "lookup-scope", "md_docs_decisions.html#autotoc_md14", null ],
      [ "ranking-fidelity", "md_docs_decisions.html#autotoc_md16", null ],
      [ "missing-instance", "md_docs_decisions.html#autotoc_md18", null ],
      [ "instance-inheritance", "md_docs_decisions.html#autotoc_md20", null ],
      [ "termination-condition", "md_docs_decisions.html#autotoc_md22", null ],
      [ "single-tu", "md_docs_decisions.html#autotoc_md24", null ],
      [ "test-oracle", "md_docs_decisions.html#autotoc_md26", null ],
      [ "citation-granularity", "md_docs_decisions.html#autotoc_md28", null ],
      [ "p3606-mode", "md_docs_decisions.html#autotoc_md30", null ],
      [ "repository", "md_docs_decisions.html#autotoc_md32", null ],
      [ "toolchain-pin", "md_docs_decisions.html#autotoc_md34", null ],
      [ "explicit-instance-routes", "md_docs_decisions.html#autotoc_md36", null ],
      [ "scope-syntax", "md_docs_decisions.html#autotoc_md38", null ],
      [ "integer-widths", "md_docs_decisions.html#autotoc_md40", null ],
      [ "value-typing", "md_docs_decisions.html#autotoc_md42", null ],
      [ "user-defined-conversions", "md_docs_decisions.html#autotoc_md44", null ],
      [ "function-types", "md_docs_decisions.html#autotoc_md46", null ],
      [ "special-member-fragment", "md_docs_decisions.html#autotoc_md48", null ],
      [ "trait-residue", "md_docs_decisions.html#autotoc_md50", null ],
      [ "value-nature", "md_docs_decisions.html#autotoc_md52", null ],
      [ "semantic-requirements", "md_docs_decisions.html#autotoc_md54", null ],
      [ "virtual-fragment", "md_docs_decisions.html#autotoc_md56", null ],
      [ "exception-specification-fragment", "md_docs_decisions.html#autotoc_md58", null ],
      [ "aggregate-fragment", "md_docs_decisions.html#autotoc_md60", null ],
      [ "class-template-members", "md_docs_decisions.html#autotoc_md62", null ],
      [ "object-model", "md_docs_decisions.html#autotoc_md64", null ],
      [ "object-fragment", "md_docs_decisions.html#autotoc_md66", null ],
      [ "object-representation", "md_docs_decisions.html#autotoc_md68", null ],
      [ "implicit-creation", "md_docs_decisions.html#autotoc_md70", null ],
      [ "initialization-profile", "md_docs_decisions.html#autotoc_md72", null ],
      [ "construction-period", "md_docs_decisions.html#autotoc_md74", null ],
      [ "owning-definition", "md_docs_decisions.html#autotoc_md76", null ],
      [ "lending-side", "md_docs_decisions.html#autotoc_md78", null ],
      [ "pointer-members", "md_docs_decisions.html#autotoc_md80", null ],
      [ "reference-representation", "md_docs_decisions.html#autotoc_md82", null ],
      [ "reference-special-cases", "md_docs_decisions.html#autotoc_md84", null ],
      [ "lending-proxy", "md_docs_decisions.html#autotoc_md86", null ],
      [ "loan-ledger", "md_docs_decisions.html#autotoc_md88", null ],
      [ "loan-term", "md_docs_decisions.html#autotoc_md90", null ],
      [ "lifetime-extension-reach", "md_docs_decisions.html#autotoc_md92", null ],
      [ "shared-owners", "md_docs_decisions.html#autotoc_md94", null ],
      [ "warrant-induction", "md_docs_decisions.html#autotoc_md96", null ],
      [ "lending-declaration", "md_docs_decisions.html#autotoc_md97", null ],
      [ "resource-books", "md_docs_decisions.html#autotoc_md98", null ]
    ] ],
    [ "Findings", "md_docs_findings.html", [
      [ "Against the Standard", "md_docs_findings.html#autotoc_md100", null ],
      [ "Compiler disagreements", "md_docs_findings.html#autotoc_md101", null ],
      [ "About the model", "md_docs_findings.html#autotoc_md102", null ],
      [ "About the plan", "md_docs_findings.html#autotoc_md103", null ],
      [ "About the library", "md_docs_findings.html#autotoc_md104", null ],
      [ "About the object model and P4222R3", "md_docs_findings.html#autotoc_md105", null ],
      [ "About owning and lending", "md_docs_findings.html#autotoc_md106", null ],
      [ "About the term of a loan", "md_docs_findings.html#autotoc_md107", null ],
      [ "Design note", "md_docs_findings.html#autotoc_md108", null ]
    ] ],
    [ "A guide to the model", "md_docs_guide.html", [
      [ "Two sides", "md_docs_guide.html#autotoc_md110", null ],
      [ "How to read the Lean", "md_docs_guide.html#autotoc_md111", null ],
      [ "The Standard side, module by module", "md_docs_guide.html#autotoc_md112", [
        [ "Std and Lint", "md_docs_guide.html#autotoc_md113", null ],
        [ "Syntax", "md_docs_guide.html#autotoc_md114", null ],
        [ "Types", "md_docs_guide.html#autotoc_md115", null ],
        [ "Outcome", "md_docs_guide.html#autotoc_md116", null ],
        [ "Deduction", "md_docs_guide.html#autotoc_md117", null ],
        [ "Generality", "md_docs_guide.html#autotoc_md118", null ],
        [ "Constraint", "md_docs_guide.html#autotoc_md119", null ],
        [ "Program", "md_docs_guide.html#autotoc_md120", null ],
        [ "Arguments", "md_docs_guide.html#autotoc_md121", null ],
        [ "Steps", "md_docs_guide.html#autotoc_md122", null ],
        [ "Identity", "md_docs_guide.html#autotoc_md123", null ],
        [ "Ordering", "md_docs_guide.html#autotoc_md124", null ],
        [ "Transitivity", "md_docs_guide.html#autotoc_md125", null ],
        [ "Specs", "md_docs_guide.html#autotoc_md126", null ],
        [ "Resolution", "md_docs_guide.html#autotoc_md127", null ],
        [ "Ranking", "md_docs_guide.html#autotoc_md128", null ],
        [ "Virtual", "md_docs_guide.html#autotoc_md129", null ],
        [ "Special", "md_docs_guide.html#autotoc_md130", null ],
        [ "Aggregate", "md_docs_guide.html#autotoc_md131", null ],
        [ "Traits", "md_docs_guide.html#autotoc_md132", null ],
        [ "Requires", "md_docs_guide.html#autotoc_md133", null ],
        [ "Models", "md_docs_guide.html#autotoc_md134", null ],
        [ "Concepts", "md_docs_guide.html#autotoc_md135", null ],
        [ "Lookup", "md_docs_guide.html#autotoc_md136", null ],
        [ "Environment", "md_docs_guide.html#autotoc_md137", null ],
        [ "Separability", "md_docs_guide.html#autotoc_md138", null ],
        [ "Erasure", "md_docs_guide.html#autotoc_md139", null ],
        [ "Mandates", "md_docs_guide.html#autotoc_md140", null ],
        [ "Sfinae", "md_docs_guide.html#autotoc_md141", null ],
        [ "Dispatch", "md_docs_guide.html#autotoc_md142", null ],
        [ "Units", "md_docs_guide.html#autotoc_md143", null ],
        [ "DependentCandidate", "md_docs_guide.html#autotoc_md144", null ],
        [ "Access", "md_docs_guide.html#autotoc_md145", null ],
        [ "Conjunction", "md_docs_guide.html#autotoc_md146", null ],
        [ "Scope", "md_docs_guide.html#autotoc_md147", null ],
        [ "Names", "md_docs_guide.html#autotoc_md148", null ],
        [ "Adl", "md_docs_guide.html#autotoc_md149", null ],
        [ "Members", "md_docs_guide.html#autotoc_md150", null ],
        [ "ClassTemplates", "md_docs_guide.html#autotoc_md151", null ],
        [ "Object", "md_docs_guide.html#autotoc_md152", null ],
        [ "Emit", "md_docs_guide.html#autotoc_md153", null ]
      ] ],
      [ "What the Standard side established", "md_docs_guide.html#autotoc_md154", null ],
      [ "The typeclass side, module by module", "md_docs_guide.html#autotoc_md155", [
        [ "Encoding", "md_docs_guide.html#autotoc_md156", null ],
        [ "Routes", "md_docs_guide.html#autotoc_md157", null ],
        [ "Arguments", "md_docs_guide.html#autotoc_md158", null ],
        [ "Conversion", "md_docs_guide.html#autotoc_md159", null ],
        [ "Inheritance", "md_docs_guide.html#autotoc_md160", null ],
        [ "Units", "md_docs_guide.html#autotoc_md161", null ],
        [ "Members", "md_docs_guide.html#autotoc_md162", null ],
        [ "Lookup", "md_docs_guide.html#autotoc_md163", null ],
        [ "ValueNature", "md_docs_guide.html#autotoc_md164", null ],
        [ "Derivation", "md_docs_guide.html#autotoc_md165", null ],
        [ "Laws", "md_docs_guide.html#autotoc_md166", null ],
        [ "Emit", "md_docs_guide.html#autotoc_md167", null ]
      ] ],
      [ "The lending side", "md_docs_guide.html#autotoc_md168", [
        [ "Owning", "md_docs_guide.html#autotoc_md169", null ],
        [ "Warrant", "md_docs_guide.html#autotoc_md170", null ],
        [ "The first fact over every run", "md_docs_guide.html#autotoc_md171", null ],
        [ "Shared owners", "md_docs_guide.html#autotoc_md172", null ],
        [ "A sum", "md_docs_guide.html#autotoc_md173", null ],
        [ "Proxy", "md_docs_guide.html#autotoc_md174", null ],
        [ "Ledger", "md_docs_guide.html#autotoc_md175", null ],
        [ "The term of a loan", "md_docs_guide.html#autotoc_md176", null ],
        [ "Resources", "md_docs_guide.html#autotoc_md177", null ]
      ] ],
      [ "From theorems to obligations", "md_docs_guide.html#autotoc_md178", null ],
      [ "What carries beyond typeclasses", "md_docs_guide.html#autotoc_md179", null ],
      [ "Running things", "md_docs_guide.html#autotoc_md180", null ]
    ] ],
    [ "Handoff", "md_docs_handoff.html", [
      [ "Where things stand, 6 December 2026", "md_docs_handoff.html#autotoc_md182", [
        [ "What phase 18 leaves owed", "md_docs_handoff.html#autotoc_md183", null ],
        [ "What waits on the author", "md_docs_handoff.html#autotoc_md184", null ]
      ] ],
      [ "Phase 16, as it stands", "md_docs_handoff.html#autotoc_md185", [
        [ "What is owed", "md_docs_handoff.html#autotoc_md186", null ]
      ] ],
      [ "What comes next", "md_docs_handoff.html#autotoc_md187", null ],
      [ "How the work runs", "md_docs_handoff.html#autotoc_md188", null ]
    ] ],
    [ "Obligations", "md_docs_obligations.html", [
      [ "Two layers, three overload sets", "md_docs_obligations.html#autotoc_md190", null ],
      [ "Harvested", "md_docs_obligations.html#autotoc_md191", null ],
      [ "Beyond the model", "md_docs_obligations.html#autotoc_md192", null ],
      [ "Semantic requirements", "md_docs_obligations.html#autotoc_md193", null ]
    ] ],
    [ "Modelling C++ overload resolution in Lean: plan", "md_docs_plan.html", [
      [ "Purpose", "md_docs_plan.html#autotoc_md195", null ],
      [ "Scope", "md_docs_plan.html#autotoc_md196", null ],
      [ "Modelling approach", "md_docs_plan.html#autotoc_md197", null ],
      [ "Traceability to the Standard", "md_docs_plan.html#autotoc_md198", null ],
      [ "Phases", "md_docs_plan.html#autotoc_md199", null ],
      [ "Target theorems", "md_docs_plan.html#autotoc_md200", null ],
      [ "Separability suspects", "md_docs_plan.html#autotoc_md201", null ],
      [ "Instance inheritance", "md_docs_plan.html#autotoc_md202", null ],
      [ "Proof obligations", "md_docs_plan.html#autotoc_md203", null ],
      [ "Algorithm-author obligations", "md_docs_plan.html#autotoc_md204", [
        [ "algorithm-constraint-accuracy", "md_docs_plan.html#autotoc_md205", null ],
        [ "callable-copying", "md_docs_plan.html#autotoc_md206", null ],
        [ "result-context-formable", "md_docs_plan.html#autotoc_md207", null ],
        [ "instance-coherence", "md_docs_plan.html#autotoc_md208", null ],
        [ "capability-tests", "md_docs_plan.html#autotoc_md209", null ],
        [ "typeclass-refinement", "md_docs_plan.html#autotoc_md210", null ],
        [ "instance-state", "md_docs_plan.html#autotoc_md211", null ],
        [ "instance-exact-type", "md_docs_plan.html#autotoc_md212", null ],
        [ "Work", "md_docs_plan.html#autotoc_md213", null ]
      ] ],
      [ "Phase 9: declarations and where to find them", "md_docs_plan.html#autotoc_md214", [
        [ "What P1787R6 did to the sections the model cites", "md_docs_plan.html#autotoc_md215", null ],
        [ "The rules to transcribe, as they stand in N5054", "md_docs_plan.html#autotoc_md216", null ],
        [ "Stages", "md_docs_plan.html#autotoc_md217", null ]
      ] ],
      [ "Phase 10: template arguments and their conversion", "md_docs_plan.html#autotoc_md218", [
        [ "The rules to transcribe, as they stand in N5054", "md_docs_plan.html#autotoc_md219", null ],
        [ "Design", "md_docs_plan.html#autotoc_md220", null ],
        [ "Stages", "md_docs_plan.html#autotoc_md221", null ]
      ] ],
      [ "Phase 11: user-defined conversions", "md_docs_plan.html#autotoc_md222", [
        [ "The rules to transcribe, as they stand in N5054", "md_docs_plan.html#autotoc_md223", null ],
        [ "Design", "md_docs_plan.html#autotoc_md224", null ],
        [ "Stages", "md_docs_plan.html#autotoc_md225", null ]
      ] ],
      [ "Phase 12: the type system, special member functions and traits", "md_docs_plan.html#autotoc_md226", [
        [ "The rules to transcribe, as they stand in N5054", "md_docs_plan.html#autotoc_md227", null ],
        [ "Design", "md_docs_plan.html#autotoc_md228", null ],
        [ "Stages", "md_docs_plan.html#autotoc_md229", null ]
      ] ],
      [ "Phase 13: semantic requirements, what satisfies and what models", "md_docs_plan.html#autotoc_md230", [
        [ "The rules to transcribe, as they stand in N5054", "md_docs_plan.html#autotoc_md231", null ],
        [ "Design", "md_docs_plan.html#autotoc_md232", null ],
        [ "Stages", "md_docs_plan.html#autotoc_md233", null ]
      ] ],
      [ "Phase 14: virtual functions, exception specifications and aggregates", "md_docs_plan.html#autotoc_md234", [
        [ "The rules to transcribe, as they stand in N5054", "md_docs_plan.html#autotoc_md235", null ],
        [ "Design", "md_docs_plan.html#autotoc_md236", null ],
        [ "Stages", "md_docs_plan.html#autotoc_md237", null ]
      ] ],
      [ "Phase 15: class templates and their members", "md_docs_plan.html#autotoc_md238", [
        [ "The rules to transcribe, as they stand in N5054", "md_docs_plan.html#autotoc_md239", null ],
        [ "Design", "md_docs_plan.html#autotoc_md240", null ],
        [ "Decisions to record (<tt>docs/decisions.md</tt>)", "md_docs_plan.html#autotoc_md241", null ],
        [ "Stages", "md_docs_plan.html#autotoc_md242", null ],
        [ "Risks, recorded so the stages can watch for them", "md_docs_plan.html#autotoc_md243", null ]
      ] ],
      [ "Phase 16: the object model", "md_docs_plan.html#autotoc_md244", [
        [ "The rules to transcribe, as they stand in N5054", "md_docs_plan.html#autotoc_md245", null ],
        [ "Design", "md_docs_plan.html#autotoc_md246", null ],
        [ "Decisions to record (<tt>docs/decisions.md</tt>)", "md_docs_plan.html#autotoc_md247", null ],
        [ "Stages", "md_docs_plan.html#autotoc_md248", null ],
        [ "Risks, recorded so the stages can watch for them", "md_docs_plan.html#autotoc_md249", null ]
      ] ],
      [ "Phase 17: owning and lending", "md_docs_plan.html#autotoc_md250", [
        [ "The rules to transcribe, as they stand in N5054", "md_docs_plan.html#autotoc_md251", null ],
        [ "Design", "md_docs_plan.html#autotoc_md252", null ],
        [ "Target theorems", "md_docs_plan.html#autotoc_md253", null ],
        [ "Decisions to record (<tt>docs/decisions.md</tt>)", "md_docs_plan.html#autotoc_md254", null ],
        [ "Stages", "md_docs_plan.html#autotoc_md255", null ],
        [ "What the phase should tell the model document", "md_docs_plan.html#autotoc_md256", null ],
        [ "Risks, recorded so the stages can watch for them", "md_docs_plan.html#autotoc_md257", null ]
      ] ],
      [ "Phase 18: the term of a loan", "md_docs_plan.html#autotoc_md258", [
        [ "The rules to transcribe, as they stand in N5054", "md_docs_plan.html#autotoc_md259", null ],
        [ "Design", "md_docs_plan.html#autotoc_md260", null ],
        [ "Target theorems", "md_docs_plan.html#autotoc_md261", null ],
        [ "Decisions to record (<tt>docs/decisions.md</tt>)", "md_docs_plan.html#autotoc_md262", null ],
        [ "Stages", "md_docs_plan.html#autotoc_md263", null ],
        [ "What the phase should tell the model document", "md_docs_plan.html#autotoc_md264", null ],
        [ "Risks, recorded so the stages can watch for them", "md_docs_plan.html#autotoc_md265", null ]
      ] ],
      [ "Open areas, to be picked up next", "md_docs_plan.html#autotoc_md266", [
        [ "expression-fragment", "md_docs_plan.html#autotoc_md267", null ],
        [ "parameter-packs", "md_docs_plan.html#autotoc_md268", null ],
        [ "closure-types", "md_docs_plan.html#autotoc_md269", null ],
        [ "type-computation", "md_docs_plan.html#autotoc_md270", null ],
        [ "template-definitions", "md_docs_plan.html#autotoc_md271", null ],
        [ "translation-units", "md_docs_plan.html#autotoc_md272", null ],
        [ "list-initialization", "md_docs_plan.html#autotoc_md273", null ],
        [ "type-breadth", "md_docs_plan.html#autotoc_md274", null ],
        [ "deduction-guides", "md_docs_plan.html#autotoc_md275", null ],
        [ "lend-selection", "md_docs_plan.html#autotoc_md276", null ],
        [ "Where to start", "md_docs_plan.html#autotoc_md277", null ]
      ] ],
      [ "Draft citations and prior art", "md_docs_plan.html#autotoc_md278", null ],
      [ "First steps", "md_docs_plan.html#autotoc_md279", null ]
    ] ],
    [ "Probes", "md_docs_probes.html", [
      [ "Step-order probe", "md_docs_probes.html#autotoc_md281", null ],
      [ "Tie-break probe", "md_docs_probes.html#autotoc_md282", null ],
      [ "Constant-argument conversion probe", "md_docs_probes.html#autotoc_md283", null ],
      [ "Who is right, 15 October 2026", "md_docs_probes.html#autotoc_md284", null ],
      [ "Library probes", "md_docs_probes.html#autotoc_md285", null ],
      [ "Algorithm probes", "md_docs_probes.html#autotoc_md286", null ]
    ] ],
    [ "Namespaces", "namespaces.html", [
      [ "Namespace List", "namespaces.html", "namespaces_dup" ],
      [ "Namespace Members", "namespacemembers.html", [
        [ "All", "namespacemembers.html", null ],
        [ "Functions", "namespacemembers_func.html", null ],
        [ "Variables", "namespacemembers_vars.html", null ]
      ] ]
    ] ],
    [ "Concepts", "concepts.html", "concepts" ],
    [ "Classes", "annotated.html", [
      [ "Class List", "annotated.html", "annotated_dup" ],
      [ "Class Index", "classes.html", null ],
      [ "Class Hierarchy", "hierarchy.html", "hierarchy" ],
      [ "Class Members", "functions.html", [
        [ "All", "functions.html", null ],
        [ "Functions", "functions_func.html", null ],
        [ "Variables", "functions_vars.html", null ]
      ] ]
    ] ],
    [ "Files", "files.html", [
      [ "File List", "files.html", "files_dup" ],
      [ "File Members", "globals.html", [
        [ "All", "globals.html", null ],
        [ "Functions", "globals_func.html", null ]
      ] ]
    ] ]
  ] ]
];

var NAVTREEINDEX =
[
"annotated.html",
"md_docs_plan.html#autotoc_md263"
];

var SYNCONMSG = 'click to disable panel synchronisation';
var SYNCOFFMSG = 'click to enable panel synchronisation';