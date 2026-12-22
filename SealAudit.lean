import Residues
import Repair
import Escape
import LotteryConstruction
import WedgeConstruction
import Lean

/-!
Executable audit, separate from every mathematical module.
Look up the upstream *types*, never proofs, and compare via the kernel.
Inspect the entire serialized declaration table, including generated proofs.
-/
open Lean Elab Command

set_option maxHeartbeats 100000000 in
run_cmd do
  let env ← getEnv
  let targets := #[
    (`HolmstromRefutations.L04.L04_C12_false,
      `Rubinstein.Lecture04.isDifferentiable_of_represents_differentiable_stronglyIncreasing_quasiconcave),
    (`HolmstromRefutations.L04.residue_false, `Rubinstein.Lecture04.aux_residue_nonorigin_witness),
    (`HolmstromRefutations.H79.R3_false, `Papers.Holmstrom1979.SignalModel.exists_dichotomousContract_of_valuable),
    (`HolmstromRefutations.H79.R3_conc_false,
      `Papers.Holmstrom1979.SignalModel.exists_dichotomousContract_of_valuable_of_riskAverse_of_concave),
    (`HolmstromRefutations.R1.R1_false, `Papers.Holmstrom1979.GeneralSignalModel.valuable_of_informative),
    (`HolmstromRefutations.P3.P3_false, `Papers.Holmstrom1979.SignalModel.valuable_iff_informative),
    (`HolmstromRefutations.P3.R4_P_false, `Papers.Holmstrom1979.SignalModel.valuable_given_iff_informative_given),
    (`HolmstromRefutations.P3.R4_P_conc_false,
      `Papers.Holmstrom1979.SignalModel.valuable_given_iff_informative_given_of_riskAverse),
    (`HolmstromRefutations.P3.CE2912_false, `Papers.Holmstrom1979.SignalModel.aux_gen_ce_integrable_residual_unconfined),
    (`HolmstromRefutations.P3.CE2699_false, `Papers.Holmstrom1979.SignalModel.aux_r4_ce_integrable_residual_unconfined)]
  for (refutation, target) in targets do
    let some neg := env.find? refutation | throwError "absent refutation {refutation}"
    let prop ← match env.find? target with
      | some src =>
        unless src.isTheorem do throwError "expected theorem {target}"
        IO.println s!"SOURCE|{refutation}|upstream"
        pure (src.type.instantiateLevelParams src.levelParams (src.levelParams.map fun _ => .zero))
      | none =>
        -- The standalone source slice contains propositions, NOT proof placeholders.
        let stmt := target.appendAfter "_asProp"
        let some (.defnInfo info) := env.find? stmt | throwError "missing statement {stmt}"
        IO.println s!"SOURCE|{refutation}|slice"
        pure info.value
    unless Kernel.isDefEqGuarded env {} neg.type (mkApp (mkConst ``Not) prop) do
      throwError "not an exact negation: {refutation}, {target}"
    IO.println s!"NEGATION|{refutation}|{target}"
  let modules := #[`Wedge, `Atoms, `Dichotomy, `Barrier, `Escape, `Tail,
    `Probes, `Law, `Regular, `Light, `Noise, `Heavy, `Prop3, `Residues,
    `Repair, `WedgeConstruction, `LotteryConstruction]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  if (env.find? `Rubinstein.Lecture04.aux_residue_nonorigin_witness_asProp).isSome then
    for mod in env.header.moduleNames do
      if (`Papers).isPrefixOf mod || (`Rubinstein).isPrefixOf mod then
        let some i := env.getModuleIdx? mod | throwError "missing source module {mod}"
        let mut proofs := 0
        for ci in env.header.moduleData[i]!.constants do
          if ci.isAxiom then throwError "axiom in standalone source {ci.name}"
          for ax in (← collectAxioms ci.name) do
            unless allowed.contains ax do throwError "standalone dependency {ci.name}: {ax}"
          if ci.isTheorem then proofs := proofs + 1
        IO.println s!"REFERENCE|{mod}|{proofs}|{env.header.moduleData[i]!.constants.size}"
  for mod in modules do
    let some i := env.getModuleIdx? mod | throwError "missing import {mod}"
    let mut num : Nat := 0
    for ci in env.header.moduleData[i]!.constants do
      let n := ci.name
      if ci.isAxiom then throwError "local axiom {n}"
      let axs := (← collectAxioms n).qsort Name.lt
      for ax in axs do
        unless allowed.contains ax do throwError "unexpected dependency {n}: {ax}"
      let kind := if ci.isTheorem then "proof" else "other"
      let axList := String.intercalate "," (axs.toList.map Name.toString)
      IO.println s!"DECL|{mod}|{kind}|{n}|{axList}"
      if ci.isTheorem then
        num := num + 1
        elabCommand (← `(#print axioms $(mkIdent n)))
    if num == 0 then throwError "empty proof inventory: {mod}"
    IO.println s!"COUNT|{mod}|{num}"
