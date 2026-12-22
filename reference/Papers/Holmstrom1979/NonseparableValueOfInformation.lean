-- Modified source slice of FormalEcon 0747db1a64949b3b1d744fa76eb46898fca7d518 (Apache-2.0).
-- Selected statements below are propositions, not assumed theorems.
/-
Holmström (1979), "Moral Hazard and Observability": *Remarks:* (1), printed p. 86. Full reference:
`papers/README.md`.

Faithfulness records: entry `H79-R1` in `ledger/paper-reference/Holmstrom1979.md`, paired with
the declaration-free record `H79-R1-book` in the same file.
-/

import Papers.Holmstrom1979.NonseparableBoundedRegime

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)

def valuable_of_informative_asProp : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (M : GeneralSignalModel Y)
    (_hdens : M.Density) (_hderiv : M.DerivsWellDefined)
    (_hFa : M.FaNonpos) (_h21 : M.InFootnote21Class) (_hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ)
    (_hsb : M.IsSecondBest s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (_hinterior : a ∈ interior M.A) (_hband : M.StrictlyInsideBand s)
    (_hG : M.PrincipalMarginalUtilityPos) (_hA : IsPreconnected M.A) (_hconc : M.AgentRiskAverse)
    (_hH2 : M.MarginalDisutilityPos) (_hH1 : M.AgentMarginalUtilityPosAt s a)
    (_hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (_hsep : M.AgentChoiceWellSeparated s a)
    (_hquad : M.AgentChoiceQuadraticGrowth s a) (_hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (_hreg : M.DiffUnderIntegralAt s a)
    (_hzf : M.ZeroFreeAlongActions) (_hinf : IsInformative M.A M.ν M.f),
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a

end GeneralSignalModel
end Papers.Holmstrom1979
