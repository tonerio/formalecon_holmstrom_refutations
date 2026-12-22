/-
Holmström (1979), "Moral Hazard and Observability": *Remarks:* (1), printed p. 86. Full reference:
`papers/README.md`.
-/
import Papers.Holmstrom1979.NonseparableDomination

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)

-- (Internal helper, not a book item.)
lemma aux_r1_routeF_of_compact (hconc : M.AgentRiskAverse) (hH2 : M.MarginalDisutilityPos)
    {a : ℝ} (hcpt : ∀ ρ > 0, IsCompact (M.A ∩ Ici (a + ρ))) : M.auxR1RouteF a := by
  intro m ρ hρ
  obtain ⟨L, hL⟩ := M.aux_r1_deriv_bounded hconc hH2 (hcpt ρ hρ) inter_subset_left (|M.c| + |m|)
  refine ⟨L, fun w hw b hb hab => hL w ⟨?_, ?_⟩ b ⟨hb, hab⟩⟩
  · linarith [hw.1, neg_abs_le M.c, abs_nonneg m]
  · linarith [hw.2, le_abs_self m, abs_nonneg M.c]

end GeneralSignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma routeI_of_bounded {X : ℝ} (hX : ∀ᵐ p ∂M.ν, |p.1| ≤ X) : auxR1RouteI M s a := by
  obtain ⟨CG, hCG⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (H.hGconc.1.continuous.continuousOn (s := Icc (-M.d) (X - M.c)))
  have hm : AEStronglyMeasurable (fun p : ℝ × Y => M.G (p.1 - s p.1)) M.ν :=
    (H.hGconc.1.continuous.measurable.comp_aemeasurable
      (measurable_fst.aemeasurable.sub H.hsm)).aestronglyMeasurable
  have hbd : ∀ᵐ p ∂M.ν, ‖M.G (p.1 - s p.1)‖ ≤ CG := by
    filter_upwards [hX, H.hsb.1.1.1] with p hXp hsp
    have hsp' : s p.1 ∈ Icc M.c (M.d + p.1) := hsp
    clear hsp
    have hsp := hsp'
    refine hCG _ ⟨?_, ?_⟩
    · linarith [hsp.2]
    · linarith [hsp.1, (abs_le.1 hXp).2]
  exact fun _ _ => ⟨1, one_pos, fun b hb _ _ => (H.hdens b hb).1.bdd_mul hm hbd⟩

-- (Internal helper, not a book item.)
lemma routeE_of_bounded {X : ℝ} (hX : ∀ᵐ p ∂M.ν, |p.1| ≤ X) : auxR1RouteE M s a := by
  obtain ⟨ρ₀, hρ₀, hsub⟩ := H.window
  have hlo : a - ρ₀ ∈ M.A := hsub ⟨le_rfl, by linarith⟩
  have hhi : a + ρ₀ ∈ M.A := hsub ⟨by linarith, le_rfl⟩
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((H.hconc _ hlo).1.continuous.continuousOn (s := Icc M.c (M.d + X)))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((H.hconc _ hhi).1.continuous.continuousOn (s := Icc M.c (M.d + X)))
  have hanti := M.aux_r1_strictAntiOn H.hA H.hH2
  set Cg : ℝ := max C₁ C₂ with hCg
  have hgbd : ∀ b ∈ Icc (a - ρ₀) (a + ρ₀), ∀ᵐ p ∂M.ν, |M.H (s p.1) b| ≤ Cg := by
    intro b hb
    filter_upwards [hX, H.hsb.1.1.1] with p hXp hsp
    have hsp' : s p.1 ∈ Icc M.c (M.d + p.1) := hsp
    clear hsp
    have hsp := hsp'
    have hw : s p.1 ∈ Icc M.c (M.d + X) := ⟨hsp.1, by linarith [hsp.2, (abs_le.1 hXp).2]⟩
    have h1 := hC₁ _ hw
    have h2 := hC₂ _ hw
    rw [Real.norm_eq_abs] at h1 h2
    have u1 : M.H (s p.1) b ≤ M.H (s p.1) (a - ρ₀) :=
      (hanti (s p.1)).antitoneOn hlo (hsub hb) hb.1
    have u2 : M.H (s p.1) (a + ρ₀) ≤ M.H (s p.1) b :=
      (hanti (s p.1)).antitoneOn (hsub hb) hhi hb.2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (M.H (s p.1) (a + ρ₀)), le_max_right C₁ C₂]
    · linarith [le_abs_self (M.H (s p.1) (a - ρ₀)), le_max_left C₁ C₂]
  refine ⟨ρ₀ / 2, by positivity, fun b₀ hb₀ _ hab => ?_⟩
  refine ContinuousWithinAt.upperSemicontinuousWithinAt ?_
  have hb₀K : b₀ ∈ Icc (a - ρ₀) (a + ρ₀) :=
    ⟨by linarith [(abs_lt.1 hab).1], by linarith [(abs_lt.1 hab).2]⟩
  have hevK : ∀ᶠ b in 𝓝[M.A] b₀, b ∈ Icc (a - ρ₀) (a + ρ₀) ∧ b ∈ M.A := by
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and self_mem_nhdsWithin
    exact Icc_mem_nhds (by linarith [(abs_lt.1 hab).1]) (by linarith [(abs_lt.1 hab).2])
  set g : ℝ → ℝ × Y → ℝ := fun b p => M.H (s p.1) b with hg
  set F : ℝ → ℝ × Y → ℝ := fun b p => M.f p.1 p.2 b with hF
  have hgm : ∀ b ∈ M.A, AEStronglyMeasurable (g b) M.ν := fun b hb =>
    (H.aemeas_H hb H.hsm).aestronglyMeasurable
  have hint : ∀ b ∈ Icc (a - ρ₀) (a + ρ₀), ∀ b' ∈ M.A,
      Integrable (fun p => g b p * F b' p) M.ν := by
    intro b hb b' hb'
    exact (H.hdens b' hb').1.bdd_mul (hgm b (hsub hb)) (c := Cg)
      ((hgbd b hb).mono fun p hp => by rwa [Real.norm_eq_abs])
  have key := aux_r1_moving_integral (μ := M.ν) (A := M.A) (b₀ := b₀) (C := Cg) (g := g)
    (F := F)
    (hevK.mono fun b hb => (H.hdens b hb.2).1) (H.hdens b₀ hb₀).1
    (hevK.mono fun b hb => (H.support hb.2).mono fun p hp => hp.le)
    (hevK.mono fun b hb => by simp only [hF]; rw [(H.hdens b hb.2).2, (H.hdens b₀ hb₀).2])
    (Eventually.of_forall fun p => ((H.hderiv b₀ hb₀).2 p.1 p.2).1.continuousWithinAt)
    (hevK.mono fun b hb => hint b hb.1 b hb.2) (hevK.mono fun b hb => hint b hb.1 b₀ hb₀)
    (hint b₀ hb₀K b₀ hb₀) (hevK.mono fun b hb => hgbd b hb.1) (hgbd b₀ hb₀K)
    (hevK.mono fun b hb => ((hgm b hb.2).sub (hgm b₀ hb₀)).mul
      (H.hdens b₀ hb₀).1.aestronglyMeasurable)
    (Eventually.of_forall fun p => (H.hH2 _ b₀ hb₀).1.continuousWithinAt)
  exact key

end AuxR1Setup

open TopologicalSpace in
-- (Internal helper, not a book item.)
lemma aux_r1_dominates_of_bounded (M : GeneralSignalModel Y) (hdens : M.Density)
    (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a)
    (hzf : M.ZeroFreeAlongActions) (hinf : IsInformative M.A M.ν M.f)
    (hX : ∃ X : ℝ, ∀ᵐ p ∂M.ν, |p.1| ≤ X)
    (hcpt : ∀ ρ > 0, IsCompact (M.A ∩ Ici (a + ρ))) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨X, hX⟩ := hX
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  exact M.aux_r1_dominates_of_routeFacts hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG
    hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf (H.routeE_of_bounded hX)
    (M.aux_r1_routeF_of_compact hconc hH2 hcpt) (H.routeI_of_bounded hX)

end GeneralSignalModel

end Papers.Holmstrom1979
