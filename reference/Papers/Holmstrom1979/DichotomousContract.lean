-- Modified source slice of FormalEcon 0747db1a64949b3b1d744fa76eb46898fca7d518 (Apache-2.0).
-- Selected statements below are propositions, not assumed theorems.
/-
Holmström (1979), §5 "Value of information": *Remarks:* (3) — a dichotomous contract improving on
the second-best sharing rule on the payoff alone.

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §2, printed pp. 76–78; §3, printed p. 80; §4, printed p. 82;
*Proposition 3.* and footnote 21, printed p. 84; *Remarks:* (3) and footnote 22, printed p. 86.
Full reference: `papers/README.md`.

Faithfulness records: entries `H79-R3` and `H79-R3-conc` in
`ledger/paper-reference/Holmstrom1979.md`.
-/
import Papers.Holmstrom1979.SignalModel

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

open scoped Classical in
/-- The contract paying `u x` when the signal lies in `Y₀` and `v x` when it lies in `Y₀ᶜ`. -/
noncomputable def dichotomousContract {Y : Type*} (Y₀ : Set Y) (u v : ℝ → ℝ) : ℝ → Y → ℝ :=
  fun x y => if y ∈ Y₀ then u x else v x

namespace SignalModel

/-- At every action `b ∈ A`: `b` is an accumulation point of `A`, `fa (x, y, b)` is the derivative
of `f (x, y, ·)` within `A` at `b` at every `(x, y)`, and `(x, y) ↦ fa (x, y, b) / f (x, y, b)` is
continuous on the set where `f (x, y, b) ≠ 0`. -/
def LikelihoodRatioContinuous {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    (M : SignalModel Y) : Prop :=
  ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧
    (∀ x y, HasDerivWithinAt (fun b' => M.f x y b') (M.fa x y b) M.A b) ∧
    ContinuousOn (fun p : ℝ × Y => M.fa p.1 p.2 b / M.f p.1 p.2 b) {p | M.f p.1 p.2 b ≠ 0}

def exists_dichotomousContract_of_valuable_asProp : Prop :=
  ∀ {n : ℕ} (M : SignalModel (Fin n → ℝ))
    (s : ℝ → ℝ) (a : ℝ) (_hsb : M.IsSecondBest s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (_hinterior : a ∈ interior M.A) (_hcont : M.LikelihoodRatioContinuous),
    (∃ (σ : ℝ → (Fin n → ℝ) → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) →
      ∃ Y₀ : Set (Fin n → ℝ), MeasurableSet Y₀ ∧ ∃ (u v : ℝ → ℝ) (a' : ℝ),
        M.StrictlyParetoDominates (dichotomousContract Y₀ u v) a' s a

def exists_dichotomousContract_of_valuable_of_riskAverse_of_concave_asProp : Prop :=
  ∀ {n : ℕ}
    (M : SignalModel (Fin n → ℝ)) (s : ℝ → ℝ) (a : ℝ) (_hsb : M.IsSecondBest s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (_hinterior : a ∈ interior M.A) (_hcont : M.LikelihoodRatioContinuous)
    (_hriskAverse : Differentiable ℝ M.U ∧ Differentiable ℝ (deriv M.U) ∧
      ∀ w, deriv (deriv M.U) w < 0)
    (_hconcave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
      ∀ w, deriv (deriv M.G) w ≤ 0)
    (_hdensity : ∀ b ∈ M.A, Integrable (fun p => M.f p.1 p.2 b) M.ν ∧ ∫ p, M.f p.1 p.2 b ∂M.ν = 1)
    (_hsupport : ∀ b ∈ M.A, ∀ᵐ p ∂M.ν, 0 < M.f p.1 p.2 b) (_hV : M.MarginalDisutilityPos)
    (_hFa : M.FaNonpos) (_hA : IsPreconnected M.A) (_hU : M.AgentMarginalUtilityNonneg)
    (_h21 : M.InFootnote21Class) (_hband : M.StrictlyInsideBand s),
    (∃ (σ : ℝ → (Fin n → ℝ) → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) →
      ∃ Y₀ : Set (Fin n → ℝ), MeasurableSet Y₀ ∧ ∃ (u v : ℝ → ℝ) (a' : ℝ),
        M.StrictlyParetoDominates (dichotomousContract Y₀ u v) a' s a

end SignalModel
end Papers.Holmstrom1979
