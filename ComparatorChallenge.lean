import BooleanAlgebrasFaithfullyBorelComplete
import FaithfulBorel436
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! The reference is defined independently of the proof. This check compares
the exported declaration to the reference proposition and audits the axioms
of both the graph challenge and the theorem for arbitrary model classes. -/

example : BooleanAlgebraChallenge.Statement :=
  FaithfulBorel.booleanAlgebras_faithfullyBorelComplete

example : BooleanAlgebraChallenge.Statement :=
  BooleanAlgebraChallenge.booleanAlgebras_faithfullyBorelComplete

example : FaithfulBorel.FaithfullyBorelComplete FaithfulBorel.baSpace FaithfulBorel.BAEq :=
  FaithfulBorel.booleanAlgebras_faithfullyBorelCompleteForModelClasses

run_cmd do
  for theoremName in [``FaithfulBorel.booleanAlgebras_faithfullyBorelComplete,
      ``FaithfulBorel.booleanAlgebras_faithfullyBorelCompleteForModelClasses] do
    let used ← Lean.collectAxioms theoremName
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    let extra := used.filter fun a => !allowed.contains a
    unless extra.isEmpty do
      throwError "{theoremName} uses additional axioms: {extra}"

#print axioms FaithfulBorel.booleanAlgebras_faithfullyBorelComplete
#print axioms FaithfulBorel.booleanAlgebras_faithfullyBorelCompleteForModelClasses
