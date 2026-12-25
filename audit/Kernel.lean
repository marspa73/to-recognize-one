import Lean.Replay

/-!
Check the compiled proof objects in a separate run. Start with Init alone
and reconstruct each module in the kernel. Refuse new logical axioms
and name clashes, even outside the exported theorems. Exclude compiler
code marked unsafe or partial, as in Lean.Environment.replay. Do not
import the original object files into the checking environment.
-/
open Lean

def main (args : List String) : IO Unit := do
  let lean := args.headD "lean"
  initSearchPath (← findSysroot lean)
  let mut env ← importModules #[{module := `Init}] {} (trustLevel := 0)
  for mod in ["ToRecognizeOne","Domain","Logic","Paper","Units","Groups","RankOne","FiniteAudit","SharpCases","Infinite","Symmetry","Joint","Exact","Small","QuantifierAudit","UnitAudit","TableAudit","Printed"] do
    let (data, _) ← readModuleData (mod ++ ".olean")
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    let mut thms := 0
    let mut skipped := 0
    for ci in data.constants do
      if ci.isPartial || ci.isUnsafe then
        skipped := skipped + 1
        continue
      if fresh.contains ci.name || env.contains ci.name then
        throw (IO.userError s!"duplicate: {ci.name}")
      match ci with
      | .axiomInfo _ => throw (IO.userError s!"new axiom: {ci.name}")
      | .thmInfo _ => thms := thms + 1
      | _ => pure ()
      fresh := fresh.insert ci.name ci
    if thms == 0 then throw (IO.userError s!"no theorems: {mod}")
    env ← Environment.replay fresh env
    for ci in data.constants do
      if !ci.isUnsafe && !ci.isPartial then
        unless env.contains ci.name do throw (IO.userError s!"missing: {ci.name}")
    IO.println s!"{mod}: replayed {fresh.size} safe constants ({thms} theorem declarations including auxiliaries), excluded {skipped} unsafe/partial."
  for n in ["ToRecognizeOne.recognition", "ToRecognizeOne.recovery", "ToRecognizeOne.sharp",
            "ToRecognizeOne.obstruction", "ToRecognizeOne.finiteRecognition", "ToRecognizeOne.twoOnThree",
            "FiniteAudit.finiteRecognition", "FiniteAudit.exactExample",
            "PaperAudit.recognition", "PaperAudit.recovery", "PaperAudit.bad_table",
            "DudakovAudit.lemma16", "GroupAudit.units",
            "RankOne.sharpOnBool", "RankPair.optimal", "SharpCases.groups",
            "SharpCases.necessaryOnTwo", "SharpCases.pointedExtensions",
            "SharpCases.necessaryOnThree", "Unbounded.failure", "Unbounded.both",
            "ToRecognizeOne.rankFour", "Symmetry.agree", "Symmetry.recognition",
            "Joint.allTests", "Joint.recognition", "Unbounded.allSix",
            "RankJump.validThree", "RankJump.coverThree", "RankJump.validTwo", "RankJump.coverTwo",
            "ToRecognizeOne.spectrum", "Exact.meaning", "Exact.exactRanks",
            "Small.single", "Small.double", "Small.leastBase", "Small.minimumBase",
            "H3.Oracle.Sentence.coincidence", "H3.Oracle.Sentence.oneSlot", "RankJump.diagonal_iff",
            "RankJump.lowerDiagonal", "ToRecognizeOne.exactRank", "Unbounded.outside",
            "Unbounded.anyGuard", "LocalColumn.strict", "LocalColumn.correct",
            "Economy.Charts.crossYes", "Economy.Charts.crossNo", "Economy.Charts.shallowYes",
            "Economy.Charts.shallowNo", "Economy.Charts.simulation", "Economy.monotone",
            "Economy.basic", "Economy.bothSigns", "Economy.shallowSigns", "Economy.uniformLower",
            "Economy.fourthTrade", "Economy.fixedCap", "Economy.uniformCaps", "Economy.printed",
            "ToRecognizeOne.quantifiers", "ToRecognizeOne.joint23", "QuantifierAudit.preserves", "QuantifierAudit.display",
            "QuantifierAudit.spellings", "QuantifierAudit.pairMeaning", "QuantifierAudit.transport",
            "QuantifierAudit.printedMinima",
            "Short.marked", "Short.unmarked", "Short.reflect", "Short.recognition",
            "Seven.monoid", "Seven.Match.atTwo", "Seven.Match.atThree", "Seven.Match.lower",
            "Seven.marked", "Seven.only", "Seven.exactTwo", "ToRecognizeOne.three", "ToRecognizeOne.seven",
            "UnitAudit.rank", "UnitAudit.agreement", "UnitAudit.tests", "UnitAudit.recognition",
            "UnitAudit.meaning", "UnitAudit.seven","TableAudit.table",
            "Printed.invariant","Printed.model","Printed.bounds","Printed.threeLetters","Printed.sevenLetters",
            "Printed.joint23","Printed.renameBest","Printed.adjoined"] do
    let some (.thmInfo _) := env.find? n.toName
      | throw (IO.userError s!"not a checked theorem: {n}")
  IO.println "Kernel replay passed."
