module

public import EconProof.Wedge
public import EconProof.Escape
public import EconProof.Dichotomy
public import EconProof.Prop3

@[expose] public section

open MeasureTheory Set Filter Topology Papers.Holmstrom1979
open Rubinstein.Lecture01 Rubinstein.Lecture02 Rubinstein.Lecture03 Rubinstein.Lecture04

theorem HolmstromRefutations.L04.L04_C12_false :
    ¬ (∀ {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ),
      Represents w u → IsDifferentiableUtility u → IsStronglyIncreasingOnOrthant u →
      IsQuasiconcaveOnOrthant u → w.IsDifferentiable) :=
  HolmstromRefutations.L04.L04_C12_false_proof

theorem HolmstromRefutations.R1.R1_false :
    ¬ (∀ {Y : Type} [MeasurableSpace Y] (N : GeneralSignalModel Y),
      N.Density → N.DerivsWellDefined → N.FaNonpos → N.InFootnote21Class →
      N.PrincipalConcave → ∀ (t : ℝ → ℝ) (a : ℝ), N.IsSecondBest t a →
      (∀ b, IsArgmax (N.agentEU (payoffOnly t)) N.A b → b = a) →
      a ∈ interior N.A → N.StrictlyInsideBand t → N.PrincipalMarginalUtilityPos →
      IsPreconnected N.A → N.AgentRiskAverse → N.MarginalDisutilityPos →
      N.AgentMarginalUtilityPosAt t a → N.AgentMarginalUtilityDifferentiableAt t a →
      N.AgentChoiceWellSeparated t a → N.AgentChoiceQuadraticGrowth t a →
      N.AgentChoiceQuadraticLowerBound t a → N.DiffUnderIntegralAt t a →
      N.ZeroFreeAlongActions → IsInformative N.A N.ν N.f →
      ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), N.StrictlyParetoDominates σ a' t a) :=
  HolmstromRefutations.R1.R1_false_proof

theorem HolmstromRefutations.H79.R3_conc_false :
    ¬ (∀ {n : ℕ} (N : SignalModel (Fin n → ℝ)) (s : ℝ → ℝ) (a : ℝ),
      N.IsSecondBest s a →
      (∀ b, IsArgmax (N.agentEU (payoffOnly s)) N.A b → b = a) →
      a ∈ interior N.A → N.LikelihoodRatioContinuous →
      (Differentiable ℝ N.U ∧ Differentiable ℝ (deriv N.U) ∧
        ∀ z, deriv (deriv N.U) z < 0) →
      (Differentiable ℝ N.G ∧ Differentiable ℝ (deriv N.G) ∧
        ∀ z, deriv (deriv N.G) z ≤ 0) →
      (∀ b ∈ N.A, Integrable (fun z => N.f z.1 z.2 b) N.ν ∧
        ∫ z, N.f z.1 z.2 b ∂N.ν = 1) →
      (∀ b ∈ N.A, ∀ᵐ z ∂N.ν, 0 < N.f z.1 z.2 b) → N.MarginalDisutilityPos →
      N.FaNonpos → IsPreconnected N.A → N.AgentMarginalUtilityNonneg →
      N.InFootnote21Class → N.StrictlyInsideBand s →
      (∃ (σ : ℝ → (Fin n → ℝ) → ℝ) (a' : ℝ), N.StrictlyParetoDominates σ a' s a) →
      ∃ Y₀ : Set (Fin n → ℝ), MeasurableSet Y₀ ∧ ∃ (u v : ℝ → ℝ) (a' : ℝ),
        N.StrictlyParetoDominates (dichotomousContract Y₀ u v) a' s a) :=
  HolmstromRefutations.H79.R3_conc_false_proof

theorem HolmstromRefutations.P3.P3_false :
    ¬ (∀ {Y : Type} [MeasurableSpace Y] (N : SignalModel Y)
    (_hM : N.Standing) (_hV : N.MarginalDisutilityPos)
    (_hFa : N.FaNonpos) (_hFa' : N.FaNegSomewhere) (_h21 : N.InFootnote21Class)
    (s : ℝ → ℝ) (a : ℝ) (_hsb : N.IsSecondBest s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (N.agentEU (payoffOnly s)) N.A b → b = a)
    (_hinterior : a ∈ interior N.A) (_hband : N.StrictlyInsideBand s)
    (_hG : N.PrincipalMarginalUtilityPos) (_hA : IsPreconnected N.A)
    (_hU : N.AgentMarginalUtilityNonneg) (_hsep : N.AgentChoiceWellSeparated s a)
    (_hquad : N.AgentChoiceQuadraticGrowth s a)
    (_hquadlb : N.AgentChoiceQuadraticLowerBound s a) (_hreg : N.DiffUnderIntegralAt s a)
    (_hzf : N.ZeroFreeAlongActions),
    (∃ (σ : ℝ → Y → ℝ) (a' : ℝ), N.StrictlyParetoDominates σ a' s a) ↔
      IsInformative N.A N.ν N.f) :=
  HolmstromRefutations.P3.P3_false_proof

theorem HolmstromRefutations.P3.R4_P_conc_false :
    ¬ (∀ {Y₁ Y₂ : Type} [MeasurableSpace (Y₁ × Y₂)] (N : SignalModel (Y₁ × Y₂))
    (s : ℝ → Y₁ → ℝ) (a : ℝ)
    (_hsb : N.IsSecondBestGiven s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (N.agentEU (payoffAndFirst s)) N.A b → b = a)
    (_hinterior : a ∈ interior N.A)
    (_hriskAverse : Differentiable ℝ N.U ∧ Differentiable ℝ (deriv N.U) ∧
      ∀ w, deriv (deriv N.U) w < 0)
    (_hprincipalConcave : Differentiable ℝ N.G ∧ Differentiable ℝ (deriv N.G) ∧
      ∀ w, deriv (deriv N.G) w ≤ 0)
    (_hV : N.MarginalDisutilityPos) (_hFa : N.FaNonpos)
    (_hdensity : ∀ b ∈ N.A, Integrable (fun p => N.f p.1 p.2 b) N.ν ∧ ∫ p, N.f p.1 p.2 b ∂N.ν = 1)
    (_hderivs : ∀ b ∈ N.A, AccPt b (𝓟 N.A) ∧ ∀ x y,
      HasDerivWithinAt (fun b' => N.f x y b') (N.fa x y b) N.A b ∧
      HasDerivWithinAt (fun b' => N.fa x y b') (N.faa x y b) N.A b)
    (_h21g : N.InFootnote21ClassGiven) (_hband : N.StrictlyInsideBandGiven s)
    (_hG : N.PrincipalMarginalUtilityPos) (_hA : IsPreconnected N.A)
    (_hU : N.AgentMarginalUtilityNonneg) (_hsep : N.AgentChoiceWellSeparatedGiven s a)
    (_hquad : N.AgentChoiceQuadraticGrowthGiven s a)
    (_hquadlb : N.AgentChoiceQuadraticLowerBoundGiven s a) (_hreg : N.DiffUnderIntegralAtGiven s a)
    (_hzf : N.ZeroFreeAlongActions),
    (∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), N.StrictlyParetoDominatesGiven σ a' s a) ↔
      IsInformativeGiven N.A N.ν N.f) :=
  HolmstromRefutations.P3.R4_P_conc_false_proof
