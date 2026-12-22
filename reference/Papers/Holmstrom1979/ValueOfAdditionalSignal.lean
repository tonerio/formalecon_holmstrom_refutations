-- Modified source slice of FormalEcon 0747db1a64949b3b1d744fa76eb46898fca7d518 (Apache-2.0).
-- Selected statements below are propositions, not assumed theorems.
/-
Holmström (1979), §5 "Value of information": *Remarks:* (4) — an additional signal `y₂` when a
signal `y₁` is already observed: the program (1)–(3) for a sharing rule on the payoff and `y₁`,
and strict Pareto dominance of such a rule by a sharing rule on the payoff, `y₁` and `y₂`.

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §2, printed p. 76; §4, printed p. 82; §5, printed pp. 83–84;
*Proposition 3.*, printed p. 84; *Remarks:* (4), printed p. 86. Full reference:
`papers/README.md`.

Faithfulness records: entries `H79-R4-P` and `H79-R4-P-conc` in
`ledger/paper-reference/Holmstrom1979.md`.
-/
import Papers.Holmstrom1979.AdditionalSignalCertaintyEquivalent
import Papers.Holmstrom1979.AdditionalSignalDominance
import Papers.Holmstrom1979.AdditionalSignalModel
import Papers.Holmstrom1979.CertaintyEquivalentRule
import Papers.Holmstrom1979.InformativeSignalDominance
import Papers.Holmstrom1979.Informativeness

open MeasureTheory Set Filter

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y₁ Y₂ : Type*} [MeasurableSpace (Y₁ × Y₂)] (M : SignalModel (Y₁ × Y₂))

def valuable_given_iff_informative_given_asProp : Prop :=
  ∀ {Y₁ Y₂ : Type} [MeasurableSpace (Y₁ × Y₂)] (M : SignalModel (Y₁ × Y₂))
    (s : ℝ → Y₁ → ℝ) (a : ℝ)
    (_hsb : M.IsSecondBestGiven s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffAndFirst s)) M.A b → b = a)
    (_hinterior : a ∈ interior M.A),
    (∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), M.StrictlyParetoDominatesGiven σ a' s a) ↔
      IsInformativeGiven M.A M.ν M.f

def valuable_given_iff_informative_given_of_riskAverse_asProp : Prop :=
  ∀ {Y₁ Y₂ : Type} [MeasurableSpace (Y₁ × Y₂)] (M : SignalModel (Y₁ × Y₂))
    (s : ℝ → Y₁ → ℝ) (a : ℝ)
    (_hsb : M.IsSecondBestGiven s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffAndFirst s)) M.A b → b = a)
    (_hinterior : a ∈ interior M.A)
    (_hriskAverse : Differentiable ℝ M.U ∧ Differentiable ℝ (deriv M.U) ∧
      ∀ w, deriv (deriv M.U) w < 0)
    (_hprincipalConcave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
      ∀ w, deriv (deriv M.G) w ≤ 0)
    (_hV : M.MarginalDisutilityPos) (_hFa : M.FaNonpos)
    (_hdensity : ∀ b ∈ M.A, Integrable (fun p => M.f p.1 p.2 b) M.ν ∧ ∫ p, M.f p.1 p.2 b ∂M.ν = 1)
    (_hderivs : ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ ∀ x y,
      HasDerivWithinAt (fun b' => M.f x y b') (M.fa x y b) M.A b ∧
      HasDerivWithinAt (fun b' => M.fa x y b') (M.faa x y b) M.A b)
    (_h21g : M.InFootnote21ClassGiven) (_hband : M.StrictlyInsideBandGiven s)
    (_hG : M.PrincipalMarginalUtilityPos) (_hA : IsPreconnected M.A)
    (_hU : M.AgentMarginalUtilityNonneg) (_hsep : M.AgentChoiceWellSeparatedGiven s a)
    (_hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (_hquadlb : M.AgentChoiceQuadraticLowerBoundGiven s a) (_hreg : M.DiffUnderIntegralAtGiven s a)
    (_hzf : M.ZeroFreeAlongActions),
    (∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), M.StrictlyParetoDominatesGiven σ a' s a) ↔
      IsInformativeGiven M.A M.ν M.f

end SignalModel
end Papers.Holmstrom1979
