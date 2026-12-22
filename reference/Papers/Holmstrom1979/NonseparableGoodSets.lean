/-
Holmström (1979), "Moral Hazard and Observability": *Remarks:* (1), printed p. 86. Full reference:
`papers/README.md`.
-/
import Papers.Holmstrom1979.NonseparableSignalModel

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

-- (Internal helper, not a book item.)
structure AuxR1Setup (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (D : Set ℝ) : Prop where
  hdens : M.Density
  hderiv : M.DerivsWellDefined
  hFa : M.FaNonpos
  h21 : M.InFootnote21Class
  hGconc : M.PrincipalConcave
  hsb : M.IsSecondBest s a
  hinterior : a ∈ interior M.A
  hband : M.StrictlyInsideBand s
  hG : M.PrincipalMarginalUtilityPos
  hA : IsPreconnected M.A
  hconc : M.AgentRiskAverse
  hH2 : M.MarginalDisutilityPos
  hH1 : M.AgentMarginalUtilityPosAt s a
  hH1d : M.AgentMarginalUtilityDifferentiableAt s a
  hsep : M.AgentChoiceWellSeparated s a
  hquad : M.AgentChoiceQuadraticGrowth s a
  hquadlb : M.AgentChoiceQuadraticLowerBound s a
  hreg : M.DiffUnderIntegralAt s a
  hzf : M.ZeroFreeAlongActions
  hinf : IsInformative M.A M.ν M.f
  DA : D ⊆ M.A
  AD : M.A ⊆ closure D
  Dc : D.Countable

-- (Internal helper, not a book item.)
noncomputable def auxR1Beta (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  fderivWithin ℝ (fun q : ℝ × ℝ => deriv (fun w => M.H w q.2) q.1) (univ ×ˢ M.A) (s x, a) (0, 1)

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma haA : a ∈ M.A := interior_subset H.hinterior

-- (Internal helper, not a book item.)
lemma hAa : M.A ∈ 𝓝 a := mem_interior_iff_mem_nhds.1 H.hinterior

-- (Internal helper, not a book item.)
lemma std : (M.auxR1Shadow a).Standing :=
  M.aux_r1_shadow_standing H.hdens H.hderiv H.hGconc H.hconc H.hzf H.haA

-- (Internal helper, not a book item.)
lemma s_mem_J : ∀ᵐ p ∂M.ν, s p.1 ∈ SignalModel.auxGenJ (M.auxR1Shadow a) := by
  filter_upwards [H.hsb.1.1.1, H.hH1] with p h1 h2
  exact SignalModel.aux_gen_mem_J.2 ⟨h1.1, h2.le⟩

-- (Internal helper, not a book item.)
lemma hsm : AEMeasurable (fun p : ℝ × Y => s p.1) M.ν := by
  classical
  set N := M.auxR1Shadow a
  have hM := H.std
  have hκ : AEMeasurable (fun p : ℝ × Y => M.H (s p.1) a) M.ν :=
    (M.aux_r1_aesm_H_a H.hdens H.hzf H.hsb H.haA).aemeasurable
  have hmem : ∀ᵐ p ∂M.ν, N.U (s p.1) ∈ N.U '' SignalModel.auxGenJ N := by
    filter_upwards [H.s_mem_J] with p hp using ⟨_, hp, rfl⟩
  refine (SignalModel.aux_gen_aemeasurable_Uinv_comp (M := N) hM hκ hmem).congr ?_
  filter_upwards [H.s_mem_J] with p hp
  exact SignalModel.aux_gen_Uinv_U hM hp

-- (Internal helper, not a book item.)
lemma aestr_f {b : ℝ} (hb : b ∈ M.A) : AEStronglyMeasurable (fun p => M.f p.1 p.2 b) M.ν :=
  (H.hdens b hb).1.aestronglyMeasurable

-- (Internal helper, not a book item.)
lemma aemeas_H {b : ℝ} (hb : b ∈ M.A) {σ : ℝ × Y → ℝ} (hσ : AEMeasurable σ M.ν) :
    AEMeasurable (fun p => M.H (σ p) b) M.ν :=
  (H.hconc b hb).1.continuous.measurable.comp_aemeasurable hσ

-- (Internal helper, not a book item.)
lemma aemeas_Hw {b : ℝ} (hb : b ∈ M.A) {σ : ℝ × Y → ℝ} (hσ : AEMeasurable σ M.ν) :
    AEMeasurable (fun p => deriv (fun w => M.H w b) (σ p)) M.ν :=
  (H.hconc b hb).2.1.continuous.measurable.comp_aemeasurable hσ

-- (Internal helper, not a book item.)
lemma aemeas_mrs : AEMeasurable (fun p : ℝ × Y => SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1)
    M.ν := by
  have hG' : Continuous (deriv M.G) := H.hGconc.2.1.continuous
  unfold SignalModel.auxGenMrs
  exact (hG'.measurable.comp_aemeasurable (measurable_fst.aemeasurable.sub H.hsm)).div
    (H.aemeas_Hw H.haA H.hsm)

-- (Internal helper, not a book item.)
lemma aemeas_beta : AEMeasurable (fun p : ℝ × Y => auxR1Beta M s a p.1) M.ν := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 H.hAa
  set t : ℕ → ℝ := fun n => r / (n + 2) with ht_def
  have htpos : ∀ n, 0 < t n := fun n => by simp only [ht_def]; positivity
  have htA : ∀ n, a + t n ∈ M.A := fun n => hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (htpos n)]
    simp only [ht_def]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have ht : Tendsto t atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h2
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n p =>
      (t n)⁻¹ * (deriv (fun w => M.H w (a + t n)) (s p.1) - deriv (fun w => M.H w a) (s p.1)))
    (fun n => ?_) ?_
  · exact ((H.aemeas_Hw (htA n) H.hsm).sub (H.aemeas_Hw H.haA H.hsm)).const_mul _
  · filter_upwards [H.hH1d] with p hp
    have hdl : Tendsto (fun n => ((0 : ℝ), t n)) atTop (𝓝 0) := by
      simpa [Prod.zero_eq_mk] using (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds ht
    have hdtop : ∀ᶠ n in atTop, (s p.1, a) + ((0 : ℝ), t n) ∈ univ ×ˢ M.A :=
      Eventually.of_forall fun n => by simpa using htA n
    have hcd : Tendsto (fun n => (t n)⁻¹ • ((0 : ℝ), t n)) atTop (𝓝 ((0 : ℝ), (1 : ℝ))) := by
      have : (fun n => (t n)⁻¹ • ((0 : ℝ), t n)) = fun _ => ((0 : ℝ), (1 : ℝ)) := by
        funext n; simp [inv_mul_cancel₀ (htpos n).ne']
      rw [this]; exact tendsto_const_nhds
    simpa [smul_eq_mul, auxR1Beta] using hp.hasFDerivWithinAt.lim hdl hdtop hcd

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

-- (Internal helper, not a book item.)
noncomputable def auxR1Rem (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a x u b : ℝ) : ℝ :=
  M.H (s x + u) b - M.H (s x) b - M.H (s x + u) a + M.H (s x) a - auxR1Beta M s a x * u * (b - a)

-- (Internal helper, not a book item.)
def auxR1S (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (D : Set ℝ) (k j : ℕ) :
    Set (ℝ × Y) :=
  {p | ∀ q : ℚ, ∀ b ∈ D, |(q : ℝ)| < ((j : ℝ) + 1)⁻¹ → |b - a| < ((j : ℝ) + 1)⁻¹ →
    |auxR1Rem M s a p.1 q b| ≤ ((k : ℝ) + 1)⁻¹ * |(q : ℝ)| * (2 * |(q : ℝ)| + |b - a|)}

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma rem_cont_u {x b : ℝ} (hb : b ∈ M.A) : Continuous (fun u => auxR1Rem M s a x u b) := by
  have h1 := (H.hconc b hb).1.continuous
  have h2 := (H.hconc a H.haA).1.continuous
  unfold auxR1Rem
  fun_prop

-- (Internal helper, not a book item.)
lemma rem_cont_b {x u : ℝ} : ContinuousOn (fun b => auxR1Rem M s a x u b) M.A := by
  intro b hb
  have h1 : ContinuousWithinAt (fun b => M.H (s x + u) b) M.A b :=
    (H.hH2 _ b hb).1.continuousWithinAt
  have h2 : ContinuousWithinAt (fun b => M.H (s x) b) M.A b := (H.hH2 _ b hb).1.continuousWithinAt
  unfold auxR1Rem
  exact (((h1.sub h2).sub continuousWithinAt_const).add continuousWithinAt_const).sub
    (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))

-- (Internal helper, not a book item.)
lemma S_full {k j : ℕ} {p : ℝ × Y} (hp : p ∈ auxR1S M s a D k j) {u b : ℝ} (hb : b ∈ M.A)
    (hu : |u| < ((j : ℝ) + 1)⁻¹) (hab : |b - a| < ((j : ℝ) + 1)⁻¹) :
    |auxR1Rem M s a p.1 u b| ≤ ((k : ℝ) + 1)⁻¹ * |u| * (2 * |u| + |b - a|) := by
  set r : ℝ := ((j : ℝ) + 1)⁻¹ with hr
  -- step 1: every `b ∈ D`, every real `u`
  have step1 : ∀ b ∈ D, |b - a| < r → ∀ u : ℝ, |u| < r →
      |auxR1Rem M s a p.1 u b| ≤ ((k : ℝ) + 1)⁻¹ * |u| * (2 * |u| + |b - a|) := by
    intro b hbD hab u hu
    have hbA := H.DA hbD
    have hO : IsOpen (Ioo (-r) r) := isOpen_Ioo
    refine aux_gen_le_of_dense (A := univ) (D := range (Rat.cast : ℚ → ℝ))
      (by rw [Rat.denseRange_cast.closure_range]) (subset_univ _) hO
      (φ := fun u => |auxR1Rem M s a p.1 u b|)
      (ψ := fun u => ((k : ℝ) + 1)⁻¹ * |u| * (2 * |u| + |b - a|))
      ((H.rem_cont_u hbA).abs.continuousOn) (by fun_prop) ?_ u ⟨mem_univ _, ?_⟩
    · rintro v ⟨⟨q, rfl⟩, hv⟩
      exact hp q b hbD (abs_lt.2 ⟨hv.1, hv.2⟩) hab
    · exact ⟨(abs_lt.1 hu).1, (abs_lt.1 hu).2⟩
  have hO : IsOpen (Ioo (a - r) (a + r)) := isOpen_Ioo
  refine aux_gen_le_of_dense H.AD H.DA hO
    (φ := fun b => |auxR1Rem M s a p.1 u b|)
    (ψ := fun b => ((k : ℝ) + 1)⁻¹ * |u| * (2 * |u| + |b - a|))
    H.rem_cont_b.abs (by fun_prop) ?_ b ⟨hb, ?_⟩
  · rintro b' ⟨hb'D, hb'O⟩
    exact step1 b' hb'D (abs_lt.2 ⟨by linarith [hb'O.1], by linarith [hb'O.2]⟩) u hu
  · exact ⟨by linarith [(abs_lt.1 hab).1], by linarith [(abs_lt.1 hab).2]⟩

omit H in
-- (Internal helper, not a book item.)
lemma S_mono (k : ℕ) : Monotone (fun j => auxR1S M s a D k j) := by
  intro j j' hjj' p hp q b hb hq hab
  have hle : ((j' : ℝ) + 1)⁻¹ ≤ ((j : ℝ) + 1)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hjj' 1)
  exact hp q b hb (lt_of_lt_of_le hq hle) (lt_of_lt_of_le hab hle)

-- (Internal helper, not a book item.)
lemma S_cover : ∀ᵐ p ∂M.ν, ∀ k : ℕ, ∃ j : ℕ, p ∈ auxR1S M s a D k j := by
  filter_upwards [H.hH1d] with p hp k
  obtain ⟨δ, hδ, hexp⟩ := M.aux_r1_mixed_expansion H.hconc H.haA H.hAa hp
    (ε := ((k : ℝ) + 1)⁻¹) (by positivity)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  refine ⟨j, fun q b hbD hq hab => ?_⟩
  have hj' : ((j : ℝ) + 1)⁻¹ < δ := by simpa [one_div] using hj
  have := hexp q b (H.DA hbD) (hq.trans hj') (hab.trans hj')
  unfold auxR1Rem auxR1Beta
  exact this

-- (Internal helper, not a book item.)
lemma S_null (k j : ℕ) : NullMeasurableSet (auxR1S M s a D k j) M.ν := by
  have e : auxR1S M s a D k j = ⋂ q : ℚ, ⋂ b ∈ D, {p : ℝ × Y | |(q : ℝ)| < ((j : ℝ) + 1)⁻¹ →
      |b - a| < ((j : ℝ) + 1)⁻¹ →
      |auxR1Rem M s a p.1 q b| ≤ ((k : ℝ) + 1)⁻¹ * |(q : ℝ)| * (2 * |(q : ℝ)| + |b - a|)} := by
    ext p; simp only [auxR1S, mem_setOf_eq, mem_iInter]
  rw [e]
  refine NullMeasurableSet.iInter fun q => NullMeasurableSet.biInter H.Dc fun b hbD => ?_
  have hbA := H.DA hbD
  by_cases h : |(q : ℝ)| < ((j : ℝ) + 1)⁻¹ ∧ |b - a| < ((j : ℝ) + 1)⁻¹
  · simp only [h.1, h.2, true_implies]
    have hm : AEMeasurable (fun p : ℝ × Y => auxR1Rem M s a p.1 q b) M.ν := by
      unfold auxR1Rem
      exact ((((H.aemeas_H hbA (H.hsm.add_const _)).sub (H.aemeas_H hbA H.hsm)).sub
        (H.aemeas_H H.haA (H.hsm.add_const _))).add (H.aemeas_H H.haA H.hsm)).sub
        ((H.aemeas_beta.mul_const _).mul_const _)
    exact (continuous_abs.measurable.comp_aemeasurable hm).aestronglyMeasurable.nullMeasurableSet_le
      aestronglyMeasurable_const
  · have : {p : ℝ × Y | |(q : ℝ)| < ((j : ℝ) + 1)⁻¹ → |b - a| < ((j : ℝ) + 1)⁻¹ →
        |auxR1Rem M s a p.1 q b| ≤ ((k : ℝ) + 1)⁻¹ * |(q : ℝ)| * (2 * |(q : ℝ)| + |b - a|)} =
        univ := by
      ext p; simp only [mem_setOf_eq, mem_univ, iff_true]
      intro h1 h2; exact absurd ⟨h1, h2⟩ h
    rw [this]; exact nullMeasurableSet_univ

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

-- (Internal helper, not a book item.)
noncomputable def auxR1Mu (M : GeneralSignalModel Y) (a : ℝ) : Measure (ℝ × Y) :=
  M.ν.withDensity fun p => ENNReal.ofReal (M.f p.1 p.2 a)

-- (Internal helper, not a book item.)
noncomputable def auxR1J (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (D : Set ℝ) (k n : ℕ) :
    ℕ := by
  classical
  exact if h : ∃ j, M.auxR1Mu a (auxR1S M s a D k j)ᶜ ≤ (2⁻¹ : ENNReal) ^ (k + n) then
    Nat.find h else 0

-- (Internal helper, not a book item.)
def auxR1T (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (D : Set ℝ) (n : ℕ) : Set (ℝ × Y) :=
  ⋂ k, auxR1S M s a D k (auxR1J M s a D k n)

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma mu_prob : IsProbabilityMeasure (M.auxR1Mu a) :=
  aux_gen_law_isProb (H.hdens a H.haA).1 (H.hzf.mono fun _ hp => (hp a H.haA).le)
    (H.hdens a H.haA).2

-- (Internal helper, not a book item.)
lemma J_exists (k n : ℕ) :
    ∃ j, M.auxR1Mu a (auxR1S M s a D k j)ᶜ ≤ (2⁻¹ : ENNReal) ^ (k + n) := by
  haveI := H.mu_prob
  have hac : M.auxR1Mu a ≪ M.ν := withDensity_absolutelyContinuous _ _
  have hT := tendsto_measure_iInter_atTop (μ := M.auxR1Mu a)
    (s := fun j => (auxR1S M s a D k j)ᶜ)
    (fun j => ((H.S_null k j).compl).mono_ac hac)
    (fun j j' hjj' => compl_subset_compl.2 (S_mono k hjj'))
    ⟨0, measure_ne_top _ _⟩
  have h0 : M.auxR1Mu a (⋂ j, (auxR1S M s a D k j)ᶜ) = 0 := by
    refine hac ?_
    have hc := H.S_cover
    rw [ae_iff] at hc
    refine measure_mono_null (fun p hp => ?_) hc
    simp only [mem_iInter, mem_compl_iff] at hp
    simp only [mem_setOf_eq, not_forall, not_exists]
    exact ⟨k, hp⟩
  rw [h0] at hT
  have hpos : (0 : ENNReal) < (2⁻¹ : ENNReal) ^ (k + n) :=
    ENNReal.pow_pos (by norm_num) _
  obtain ⟨j, hj⟩ := (hT.eventually (gt_mem_nhds hpos)).exists
  exact ⟨j, hj.le⟩

-- (Internal helper, not a book item.)
lemma J_spec (k n : ℕ) :
    M.auxR1Mu a (auxR1S M s a D k (auxR1J M s a D k n))ᶜ ≤ (2⁻¹ : ENNReal) ^ (k + n) := by
  classical
  unfold auxR1J
  rw [dif_pos (H.J_exists k n)]
  exact Nat.find_spec (H.J_exists k n)

-- (Internal helper, not a book item.)
lemma J_mono (k : ℕ) : Monotone (auxR1J M s a D k) := by
  classical
  intro n n' hnn'
  unfold auxR1J
  rw [dif_pos (H.J_exists k n), dif_pos (H.J_exists k n')]
  refine Nat.find_mono fun j hj => hj.trans ?_
  exact pow_le_pow_right_of_le_one' (by norm_num) (by omega)

-- (Internal helper, not a book item.)
lemma T_mono : Monotone (auxR1T M s a D) := by
  intro n n' hnn' p hp
  simp only [auxR1T, mem_iInter] at hp ⊢
  exact fun k => S_mono k (H.J_mono k hnn') (hp k)

-- (Internal helper, not a book item.)
lemma T_null (n : ℕ) : NullMeasurableSet (auxR1T M s a D n) M.ν :=
  NullMeasurableSet.iInter fun k => H.S_null k _

-- (Internal helper, not a book item.)
lemma T_compl_le (n : ℕ) :
    M.auxR1Mu a (auxR1T M s a D n)ᶜ ≤ 2 * (2⁻¹ : ENNReal) ^ n := by
  unfold auxR1T
  rw [compl_iInter]
  refine (measure_iUnion_le _).trans ?_
  calc ∑' k, M.auxR1Mu a (auxR1S M s a D k (auxR1J M s a D k n))ᶜ
      ≤ ∑' k : ℕ, (2⁻¹ : ENNReal) ^ n * (2⁻¹ : ENNReal) ^ k :=
        ENNReal.tsum_le_tsum fun k => (H.J_spec k n).trans (by rw [pow_add, mul_comm])
    _ = 2 * (2⁻¹ : ENNReal) ^ n := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          mul_comm]

-- (Internal helper, not a book item.)
lemma T_cover : ∀ᵐ p ∂M.ν, ∃ n, p ∈ auxR1T M s a D n := by
  set N : Set (ℝ × Y) := ⋂ n, (auxR1T M s a D n)ᶜ with hN
  have hμN : M.auxR1Mu a N = 0 := by
    have hlim : Tendsto (fun n : ℕ => 2 * (2⁻¹ : ENNReal) ^ n) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ENNReal)) (by norm_num))
        (Or.inr (by norm_num : (2 : ENNReal) ≠ ⊤))
      simpa using this
    refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) bot_le
    exact (measure_mono (iInter_subset _ n)).trans (H.T_compl_le n)
  have hdm : AEMeasurable (fun p : ℝ × Y => ENNReal.ofReal (M.f p.1 p.2 a)) M.ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable (H.aestr_f H.haA).aemeasurable
  have h0 := (withDensity_apply_eq_zero' hdm).1 hμN
  have h0' : ∀ᵐ p ∂M.ν, p ∉ {x | ENNReal.ofReal (M.f x.1 x.2 a) ≠ 0} ∩ N :=
    measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h0', H.hzf] with p hp hfp
  by_contra hc
  push Not at hc
  apply hp
  refine ⟨?_, ?_⟩
  · simp only [mem_setOf_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hfp a H.haA
  · simp only [hN, mem_iInter, mem_compl_iff]; exact hc

-- (Internal helper, not a book item.)
lemma T_rem (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ p ∈ auxR1T M s a D n, ∀ u b, b ∈ M.A → |u| < τ → |b - a| < τ →
      |auxR1Rem M s a p.1 u b| ≤ ε * |u| * (2 * |u| + |b - a|) := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨((auxR1J M s a D k n : ℝ) + 1)⁻¹, by positivity, fun p hp u b hb hu hab => ?_⟩
  have hpk : p ∈ auxR1S M s a D k (auxR1J M s a D k n) := by
    simp only [auxR1T, mem_iInter] at hp; exact hp k
  refine (H.S_full hpk hb hu hab).trans ?_
  have hk' : ((k : ℝ) + 1)⁻¹ ≤ ε := by rw [← one_div]; exact hk.le
  have : 0 ≤ |u| * (2 * |u| + |b - a|) := by positivity
  calc ((k : ℝ) + 1)⁻¹ * |u| * (2 * |u| + |b - a|) = ((k : ℝ) + 1)⁻¹ * (|u| * (2 * |u| + |b - a|))
        := by ring
    _ ≤ ε * (|u| * (2 * |u| + |b - a|)) := mul_le_mul_of_nonneg_right hk' this
    _ = ε * |u| * (2 * |u| + |b - a|) := by ring

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

-- (Internal helper, not a book item.)
def auxR1Good (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (D : Set ℝ) (n : ℕ) :
    Set (ℝ × Y) :=
  SignalModel.auxGenGood (M.auxR1Shadow a) s a D n ∩
    ({p | |auxR1Beta M s a p.1| ≤ (n : ℝ) + 1} ∩ auxR1T M s a D n)

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma gen_mono : Monotone (SignalModel.auxGenGood (M.auxR1Shadow a) s a D) := by
  intro m n hmn p hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := inv_anti₀ hpos hmn'
  have hinv0 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  refine ⟨h1.trans hmn', by linarith, by linarith, ?_, h5.trans hmn', ?_⟩
  · have := (SignalModel.aux_strictAnti_deriv_U H.std).antitone
      (show s p.1 + ((n : ℝ) + 1)⁻¹ ≤ s p.1 + ((m : ℝ) + 1)⁻¹ by linarith)
    linarith
  · intro b hb hab
    have h := h6 b hb (lt_of_lt_of_le hab hinv)
    refine h.trans ?_
    rcases le_or_gt 0 (M.f p.1 p.2 a) with hfa | hfa
    · change (m + 1 : ℝ) * (b - a) ^ 2 * M.f p.1 p.2 a ≤ (n + 1 : ℝ) * (b - a) ^ 2 * M.f p.1 p.2 a
      gcongr
    · have : |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)| ≥ 0 := abs_nonneg _
      change |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)| ≤
        (m + 1 : ℝ) * (b - a) ^ 2 * M.f p.1 p.2 a at h
      change (m + 1 : ℝ) * (b - a) ^ 2 * M.f p.1 p.2 a ≤ (n + 1 : ℝ) * (b - a) ^ 2 * M.f p.1 p.2 a
      have hXf : 0 ≤ (b - a) ^ 2 * M.f p.1 p.2 a := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 hmn') hXf]

-- (Internal helper, not a book item.)
lemma gen_null (n : ℕ) :
    NullMeasurableSet (SignalModel.auxGenGood (M.auxR1Shadow a) s a D n) M.ν := by
  set r : ℝ := ((n : ℝ) + 1)⁻¹ with hr
  have hs := H.hsm
  have hx : AEMeasurable (fun p : ℝ × Y => p.1) M.ν := measurable_fst.aemeasurable
  have n1 : NullMeasurableSet {p : ℝ × Y | |p.1| ≤ (n : ℝ) + 1} M.ν :=
    (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const
      ).nullMeasurableSet
  have n2 : NullMeasurableSet {p : ℝ × Y | M.c + r ≤ s p.1} M.ν :=
    aestronglyMeasurable_const.nullMeasurableSet_le hs.aestronglyMeasurable
  have n3 : NullMeasurableSet {p : ℝ × Y | s p.1 + r ≤ M.d + p.1} M.ν :=
    (hs.add_const r).aestronglyMeasurable.nullMeasurableSet_le
      (hx.const_add M.d).aestronglyMeasurable
  have n4 : NullMeasurableSet {p : ℝ × Y | r ≤ deriv (fun w => M.H w a) (s p.1 + r)} M.ν :=
    aestronglyMeasurable_const.nullMeasurableSet_le
      (H.aemeas_Hw H.haA (hs.add_const r)).aestronglyMeasurable
  have n5 : NullMeasurableSet {p : ℝ × Y |
      |SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1| ≤ (n : ℝ) + 1} M.ν :=
    (continuous_abs.measurable.comp_aemeasurable H.aemeas_mrs).aestronglyMeasurable
      |>.nullMeasurableSet_le aestronglyMeasurable_const
  have n6 : NullMeasurableSet {p : ℝ × Y | ∀ b ∈ D, |b - a| < r →
      |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)| ≤
        ((n : ℝ) + 1) * (b - a) ^ 2 * M.f p.1 p.2 a} M.ν := by
    have e : {p : ℝ × Y | ∀ b ∈ D, |b - a| < r →
        |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)| ≤
          ((n : ℝ) + 1) * (b - a) ^ 2 * M.f p.1 p.2 a} =
        ⋂ b ∈ D, {p : ℝ × Y | |b - a| < r →
          |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)| ≤
            ((n : ℝ) + 1) * (b - a) ^ 2 * M.f p.1 p.2 a} := by
      ext p; simp only [mem_setOf_eq, mem_iInter]
    rw [e]
    refine NullMeasurableSet.biInter H.Dc (fun b hb => ?_)
    by_cases hab : |b - a| < r
    · simp only [hab, true_implies]
      have hfb := (H.aestr_f (H.DA hb)).aemeasurable
      have hfa := (H.aestr_f H.haA).aemeasurable
      have hfa' := H.hreg.1.aemeasurable
      exact (continuous_abs.measurable.comp_aemeasurable
        ((hfb.sub hfa).sub (hfa'.mul_const (b - a)))).aestronglyMeasurable.nullMeasurableSet_le
        (hfa.const_mul (((n : ℝ) + 1) * (b - a) ^ 2)).aestronglyMeasurable
    · simp only [hab, false_implies, setOf_true]
      exact nullMeasurableSet_univ
  exact n1.inter (n2.inter (n3.inter (n4.inter (n5.inter n6))))

-- (Internal helper, not a book item.)
lemma gen_cover : ∀ᵐ p ∂M.ν, ∃ n, p ∈ SignalModel.auxGenGood (M.auxR1Shadow a) s a D n := by
  have hstd := H.std
  have hU'c : Continuous (deriv (fun w => M.H w a)) := (H.hconc a H.haA).2.1.continuous
  obtain ⟨r₀, hr₀, hnhds⟩ := aux_mem_nhds_of_mem_interior H.hinterior
  have hAa : M.A ∈ 𝓝 a := H.hAa
  filter_upwards [H.hzf, H.hband, H.hH1] with p hzp hb hUs
  have hfa : 0 < M.f p.1 p.2 a := hzp a H.haA
  obtain ⟨Ct, rT, hrT, hT⟩ := aux_taylor_bound (φ := fun b => M.f p.1 p.2 b)
    (φ' := fun b => M.fa p.1 p.2 b) (φ'' := M.faa p.1 p.2 a) hr₀
    (fun t ht =>
      ((H.hderiv t (mem_of_mem_nhds (hnhds t ht))).2 p.1 p.2).1.hasDerivAt (hnhds t ht))
    (((H.hderiv a H.haA).2 p.1 p.2).2.hasDerivAt hAa)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.continuousAt_iff.1 hU'c.continuousAt
    (deriv (fun w => M.H w a) (s p.1) / 2) (by linarith)
  set mr := SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 with hmr
  set L : ℝ := max (max (max |p.1| (1 / (s p.1 - M.c))) (max (1 / (M.d + p.1 - s p.1)) (2 / ρ)))
    (max (max (2 / deriv (fun w => M.H w a) (s p.1)) |mr|) (max (Ct / M.f p.1 p.2 a) (1 / rT)))
    with hL
  obtain ⟨n, hn⟩ := exists_nat_gt L
  refine ⟨n, ?_⟩
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  have hLK : L < K := by linarith
  have hsc : 0 < s p.1 - M.c := by linarith [hb.1]
  have hds : 0 < M.d + p.1 - s p.1 := by linarith [hb.2]
  have hrle : ∀ q : ℝ, 0 < q → 1 / q ≤ L → K⁻¹ < q := by
    intro q hq h
    have h1 : 1 / q < K := lt_of_le_of_lt h hLK
    rw [inv_lt_comm₀ hKpos hq]
    simpa [one_div] using h1
  have hL1 : |p.1| ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hL2 : 1 / (s p.1 - M.c) ≤ L :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hL3 : 1 / (M.d + p.1 - s p.1) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hL4 : 2 / ρ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hL5 : 2 / deriv (fun w => M.H w a) (s p.1) ≤ L :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hL6 : |mr| ≤ L :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hL7 : Ct / M.f p.1 p.2 a ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL8 : 1 / rT ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hr1 := hrle _ hsc hL2
  have hr2 := hrle _ hds hL3
  have hr3 : K⁻¹ < ρ / 2 := hrle _ (by linarith) (by rw [one_div_div]; exact hL4)
  have hr4 : K⁻¹ < deriv (fun w => M.H w a) (s p.1) / 2 :=
    hrle _ (by linarith) (by rw [one_div_div]; exact hL5)
  have hr5 := hrle _ hrT hL8
  have hKinv : 0 < K⁻¹ := inv_pos.2 hKpos
  refine ⟨by linarith, show M.c + K⁻¹ ≤ s p.1 by linarith,
    show s p.1 + K⁻¹ ≤ M.d + p.1 by linarith, ?_, by linarith, ?_⟩
  · have hd : dist (s p.1 + K⁻¹) (s p.1) < ρ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hKinv]; linarith
    have := hρU hd
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).1
    change K⁻¹ ≤ deriv (fun w => M.H w a) (s p.1 + K⁻¹)
    linarith
  · intro b _ hab
    have h1 := hT b (le_of_lt (lt_of_lt_of_le hab hr5.le))
    have hCt : Ct ≤ K * M.f p.1 p.2 a := by
      have := (div_le_iff₀ hfa).1 (hL7.trans hLK.le)
      linarith
    calc |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)| ≤ Ct * (b - a) ^ 2 := h1
      _ ≤ K * M.f p.1 p.2 a * (b - a) ^ 2 := mul_le_mul_of_nonneg_right hCt (sq_nonneg _)
      _ = K * (b - a) ^ 2 * M.f p.1 p.2 a := by ring

-- (Internal helper, not a book item.)
lemma good_mono : Monotone (auxR1Good M s a D) := by
  intro m n hmn p hp
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨H.gen_mono hmn h1, ?_, H.T_mono hmn h3⟩
  have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  exact (show |auxR1Beta M s a p.1| ≤ (m : ℝ) + 1 from h2).trans this

-- (Internal helper, not a book item.)
lemma good_null (n : ℕ) : NullMeasurableSet (auxR1Good M s a D n) M.ν := by
  refine (H.gen_null n).inter (NullMeasurableSet.inter ?_ (H.T_null n))
  exact (continuous_abs.measurable.comp_aemeasurable H.aemeas_beta).aestronglyMeasurable
    |>.nullMeasurableSet_le aestronglyMeasurable_const

-- (Internal helper, not a book item.)
lemma good_cover : ∀ᵐ p ∂M.ν, ∃ n, p ∈ auxR1Good M s a D n := by
  filter_upwards [H.gen_cover, H.T_cover] with p ⟨n₁, h1⟩ ⟨n₃, h3⟩
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge |auxR1Beta M s a p.1|
  refine ⟨max n₁ (max n₂ n₃), H.gen_mono (le_max_left _ _) h1, ?_,
    H.T_mono ((le_max_right _ _).trans (max_le_iff.2 ⟨le_rfl, le_max_right _ _⟩) |>.trans
      (le_refl _)) ?_⟩
  · have : (n₂ : ℝ) ≤ (max n₁ (max n₂ n₃) : ℕ) := by
      exact_mod_cast (le_max_left n₂ n₃).trans (le_max_right _ _)
    change |auxR1Beta M s a p.1| ≤ ((max n₁ (max n₂ n₃) : ℕ) : ℝ) + 1
    linarith
  · exact H.T_mono (le_max_right n₂ n₃) h3

-- (Internal helper, not a book item.)
lemma good_taylor {n : ℕ} {p : ℝ × Y} (hp : p ∈ auxR1Good M s a D n) {b : ℝ} (hb : b ∈ M.A)
    (hab : |b - a| < ((n : ℝ) + 1)⁻¹) :
    |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)| ≤
      ((n : ℝ) + 1) * (b - a) ^ 2 * M.f p.1 p.2 a := by
  have hcont : ContinuousOn (fun b => M.f p.1 p.2 b) M.A :=
    fun b hb => ((H.hderiv b hb).2 p.1 p.2).1.continuousWithinAt
  have hO : IsOpen (Ioo (a - ((n : ℝ) + 1)⁻¹) (a + ((n : ℝ) + 1)⁻¹)) := isOpen_Ioo
  refine aux_gen_le_of_dense H.AD H.DA hO
    (φ := fun b => |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)|)
    (ψ := fun b => ((n : ℝ) + 1) * (b - a) ^ 2 * M.f p.1 p.2 a) ?_ ?_ ?_ b
    ⟨hb, by rw [mem_Ioo]; constructor <;> linarith [(abs_lt.1 hab).1, (abs_lt.1 hab).2]⟩
  · exact (((hcont.sub continuousOn_const).sub
      ((continuousOn_id.sub continuousOn_const).const_smul (M.fa p.1 p.2 a)))).abs
  · exact ((continuousOn_id.sub continuousOn_const).pow 2).const_smul ((n : ℝ) + 1)
      |>.mul continuousOn_const
  · rintro b' ⟨hb'D, hb'O⟩
    have : |b' - a| < ((n : ℝ) + 1)⁻¹ := by
      rw [mem_Ioo] at hb'O; rw [abs_lt]; constructor <;> linarith
    exact hp.1.2.2.2.2.2 b' hb'D this

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979
