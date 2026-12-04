import CODE.Leangrep

/-!
# Every definition PLAN.md Phase 19 made total unfolds

One `example` for each, naming its equation lemma: `f.eq_def` for a structural or
`termination_by` definition, `f.eq_1` for a `partial_fixpoint` one. A `partial def` has neither,
so a definition that turns `partial` again breaks the build here. A `private` definition cannot be
named from this file; `scripts/lint.sh` and `scripts/partial-allowed.txt` cover it (and every
other one). Nothing else is in this module: it states no theorem.
-/
namespace Leangrep

-- P19.1
example := @Ignore.Error.isPartial.eq_def
example := @Ignore.Error.isIo.eq_def
example := @Ignore.Error.ioError.eq_def
example := @Ignore.Error.depth.eq_def
example := @Ignore.Error.toString.eq_def
example := @RegexAutomata.Dfa.Sparse.Transitions.states.go.eq_def
example := @RegexAutomata.Dfa.Sparse.Transitions.validate.eq_def
example := @RegexAutomata.Dfa.Sparse.Transitions.writeTo.eq_def

-- P19.2
example := @RegexSyntax.Ast.Print.printClassSet.eq_def
example := @RegexSyntax.Ast.Print.printClassItem.eq_def
example := @RegexSyntax.Ast.Print.print.eq_def
example := @RegexSyntax.Ast.Parse.nestAst.eq_def
example := @RegexSyntax.Ast.Parse.nestClassSet.eq_def
example := @RegexSyntax.Ast.Parse.nestClassItem.eq_def
example := @RegexSyntax.Hir.Print.print.eq_def

-- P19.3
example := @GrepRegex.AstAnalysis.fromAstImpl.eq_def
example := @GrepRegex.AstAnalysis.fromAstClassSet.eq_def
example := @GrepRegex.AstAnalysis.fromAstClassSetItem.eq_def
example := @GrepRegex.Ban.check.eq_def
example := @GrepRegex.stripFromMatchAscii.eq_def
example := @GrepRegex.removeMatchingBytes.eq_def

-- P19.4
example := @RegexSyntax.Hir.Translate.classSetUnicode.eq_def
example := @RegexSyntax.Hir.Translate.classSetItemUnicode.eq_def
example := @RegexSyntax.Hir.Translate.classSetBytes.eq_def
example := @RegexSyntax.Hir.Translate.classSetItemBytes.eq_def
example := @RegexSyntax.Hir.Translate.translatePiece.eq_def
example := @RegexSyntax.Hir.Translate.translate.eq_def
example := @RegexSyntax.Hir.Translate.translateConcat.eq_def

-- P19.5
example := @RegexSyntax.Hir.Literal.Extractor.extract.eq_def
example := @RegexSyntax.Hir.Literal.Extractor.extractConcat.eq_def
example := @RegexSyntax.Hir.Literal.Extractor.extractAlternation.eq_def
example := @RegexSyntax.Hir.Literal.Extractor.extractRepetition.eq_def
example := @GrepRegex.Extractor.extract.eq_def
example := @GrepRegex.Extractor.extractConcat.eq_def
example := @GrepRegex.Extractor.extractAlternation.eq_def
example := @GrepRegex.Extractor.extractRepetition.eq_def

-- P19.6
example := @RegexAutomata.Nfa.Thompson.Compiler.c.eq_def
example := @RegexAutomata.Nfa.Thompson.Compiler.cAltSlice.eq_def
example := @RegexAutomata.Nfa.Thompson.Compiler.cCap.eq_def
example := @RegexAutomata.Nfa.Thompson.Compiler.cRepetition.eq_def
example := @RegexAutomata.Nfa.Thompson.Compiler.cBounded.eq_def
example := @RegexAutomata.Nfa.Thompson.Compiler.cAtLeast.eq_def
example := @RegexAutomata.Nfa.Thompson.Compiler.cZeroOrOne.eq_def
example := @RegexAutomata.Nfa.Thompson.Compiler.cExactly.eq_def

-- P19.7
example := @Ignore.Ignore.parents.go.eq_def
example := @Bstr.Unicode.Grapheme.graphemeIndices.go.eq_def
example := @Ignore.Gitignore.matchedPathOrAnyParents.up.eq_def
example := @Matcher.Interpolate.interpolate.go.eq_def

-- P19.8
example := @Lexopt.Parser.next.eq_def
example := @Lexopt.Parser.next.fromSource.eq_def
example := @Lexopt.ValuesIter.collect.go.eq_def
example := @Core.Flags.Parser.parse.go.eq_def
example := @Globset.Tokens.tokensToRegex.eq_def
example := @Globset.Parser.parse.eq_def

-- P19.9
example := @Memchr.memmem.TwoWay.find.eq_def
example := @Memchr.memmem.TwoWay.rfind.eq_def

-- P19.10
example := @RegexSyntax.Hir.nodeCount.eq_def
example := @RegexSyntax.Hir.alternationGo.eq_def
example := @RegexSyntax.Hir.liftCommonPrefixGo.eq_def

-- P19.11
example := @RegexAutomata.Nfa.Thompson.PikeVM.epsilonClosureExplore.eq_1
example := @RegexAutomata.Nfa.Thompson.PikeVM.epsilonClosure.go.eq_1
example := @RegexAutomata.Nfa.Thompson.PikeVM.nexts.go.eq_1
example := @RegexAutomata.Nfa.Thompson.PikeVM.searchLoop.eq_1

-- P19.12
example := @RegexAutomata.Hybrid.Search.scanRev.eq_def
example := @RegexAutomata.Hybrid.Search.fwdLoop.eq_def
example := @RegexAutomata.Hybrid.Search.fwdAfter.eq_def
example := @RegexAutomata.Hybrid.Search.revLoop.eq_def
example := @RegexAutomata.Hybrid.Search.revAfter.eq_def

-- P19.13
example := @RegexAutomata.Hybrid.Lazy.addState.eq_def
example := @RegexAutomata.Hybrid.Lazy.nextStateId.eq_def
example := @RegexAutomata.Hybrid.Lazy.tryClearCache.eq_def
example := @RegexAutomata.Hybrid.Lazy.clearCache.eq_def
example := @RegexAutomata.Hybrid.Lazy.initCache.eq_def
