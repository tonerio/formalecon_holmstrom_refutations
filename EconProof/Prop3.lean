module

public import EconProof.Heavy

@[expose] public section

/-!
EconProof to H79-P3 and H79-R4-P-conc in FormalEcon 0747db1.
The statements below bind the entire upstream hypothesis lists at universe
zero. Neither direction is obtained by invoking either upstream equivalence.
-/
open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.P3
set_option maxHeartbeats 800000

lemma interior_zero : (0:ℝ) ∈ interior M.A :=
  mem_interior_iff_mem_nhds.mpr (op.mem_nhds zero)
lemma Gpos : M.PrincipalMarginalUtilityPos := by
  simp [SignalModel.PrincipalMarginalUtilityPos,M]
lemma Unn : M.AgentMarginalUtilityNonneg := by
  refine Eventually.of_forall fun z w hw => ?_
  have hw1 : 1 ≤ w := hw.1
  change 0 ≤ deriv U w
  rw [derivU,DU]; split_ifs with h
  · linarith
  · exact inv_nonneg.mpr (by linarith)
theorem strict_without_information :
    (∃ (σ : Rule) (b : ℝ), M.StrictlyParetoDominates σ b s 0) ∧
      ¬ IsInformative M.A M.ν M.f :=
  ⟨⟨noise,valuable⟩,fun hi => hi noninfo⟩

/-- Negation of SignalModel.valuable_iff_informative at Type 0. -/
theorem P3_false_proof :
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
      IsInformative N.A N.ν N.f) := by
  intro h
  exact strict_without_information.2 ((h M standing marginal fosd strict_cdf footnote s 0 second
    unique interior_zero band Gpos isPreconnected_Ioo Unn sep growth lower reg zeroFree).mp
    strict_without_information.1)

def firstS (x : ℝ) (_ : Unit) := s x
lemma second_given : M.IsSecondBestGiven firstS 0 :=
  ⟨second.1, fun t b h => second.2 (fun x => t x ()) b h⟩
lemma given21 : M.InFootnote21ClassGiven :=
  .inl fun b _ => ⟨fun x _ => ddens x b / dens x b,Eventually.of_forall fun _ => rfl⟩
lemma noninfo_given : IsNoninformativeGiven M.A M.ν M.f :=
  ⟨fun x _ => dens x,fun _ _ _ => 1,fun _ _ => Eventually.of_forall fun _ => (mul_one _).symm⟩
theorem strict_without_information_given :
    (∃ (σ : Rule) (b : ℝ), M.StrictlyParetoDominatesGiven σ b firstS 0) ∧
      ¬ IsInformativeGiven M.A M.ν M.f :=
  ⟨⟨noise,valuable⟩,fun hi => hi noninfo_given⟩

/-- Negation of the repaired Remark 4 proposition, not H79-R4's definition. -/
theorem R4_P_conc_false_proof :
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
      IsInformativeGiven N.A N.ν N.f) := by
  intro h
  exact strict_without_information_given.2 ((h M firstS 0 second_given unique interior_zero risk
    standing.principal_concave marginal fosd density standing.derivs_wellDefined given21 band Gpos
    isPreconnected_Ioo Unn sep growth lower reg zeroFree).mp strict_without_information_given.1)

end HolmstromRefutations.P3
