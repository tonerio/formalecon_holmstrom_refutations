/-
Holmström (1979), "Moral Hazard and Observability": *Remarks:* (1), printed p. 86. Full reference:
`papers/README.md`.
-/
import Papers.Holmstrom1979.NonseparableGoodSets

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_r1_mvt {φ : ℝ → ℝ} (hd : Differentiable ℝ φ) {lo hi L x y : ℝ}
    (hb : ∀ w ∈ Icc lo hi, |deriv φ w| ≤ L) (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) :
    |φ y - φ x| ≤ L * |y - x| := by
  have := (convex_Icc lo hi).norm_image_sub_le_of_norm_deriv_le (fun w _ => hd w)
    (fun w hw => by rw [Real.norm_eq_abs]; exact hb w hw) hx hy
  simpa [Real.norm_eq_abs] using this

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma support {b : ℝ} (hb : b ∈ M.A) : ∀ᵐ p ∂M.ν, 0 < M.f p.1 p.2 b :=
  H.hzf.mono fun _ hp => hp b hb

omit H in
-- (Internal helper, not a book item.)
lemma good_s_mem {n : ℕ} {p : ℝ × Y} (hp : p ∈ auxR1Good M s a D n) :
    s p.1 ∈ Icc M.c (M.d + ((n : ℝ) + 1)) := by
  obtain ⟨⟨hx, h2, h3, -⟩, -⟩ := hp
  have hr : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  change M.c + ((n : ℝ) + 1)⁻¹ ≤ s p.1 at h2
  change s p.1 + ((n : ℝ) + 1)⁻¹ ≤ M.d + p.1 at h3
  exact ⟨by linarith, by linarith [(abs_le.1 hx).2]⟩

-- (Internal helper, not a book item.)
lemma good_Hw_pos {n : ℕ} {p : ℝ × Y} (hp : p ∈ auxR1Good M s a D n) :
    ((n : ℝ) + 1)⁻¹ ≤ deriv (fun w => M.H w a) (s p.1) := by
  obtain ⟨⟨-, -, -, h4, -⟩, -⟩ := hp
  change ((n : ℝ) + 1)⁻¹ ≤ deriv (fun w => M.H w a) (s p.1 + ((n : ℝ) + 1)⁻¹) at h4
  have := (SignalModel.aux_strictAnti_deriv_U H.std).antitone
    (le_add_of_nonneg_right (by positivity) : s p.1 ≤ s p.1 + ((n : ℝ) + 1)⁻¹)
  change deriv (fun w => M.H w a) (s p.1 + ((n : ℝ) + 1)⁻¹) ≤ deriv (fun w => M.H w a) (s p.1)
    at this
  linarith

-- (Internal helper, not a book item.)
lemma pert_ae {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) :
    ∀ᵐ p ∂M.ν,
      M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) a = M.H (s p.1) a + t * η p ∧
      SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 ∈ Icc M.c (M.d + p.1) ∧
      |SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 - s p.1| ≤
        ((n : ℝ) + 1) * (|t| * |η p|) ∧
      |SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 - s p.1| ≤ ((n : ℝ) + 1)⁻¹ / 2 ∧
      (p ∉ auxR1Good M s a D n → SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 = s p.1)
      ∧ (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 ∈
          SignalModel.auxGenJ (M.auxR1Shadow a)) := by
  filter_upwards [hC, hn, H.s_mem_J, H.hsb.1.1.1] with p hCp hnp hsJ hsI
  rw [SignalModel.AuxGenSetup.pert_apply]
  by_cases hp : p ∈ auxR1Good M s a D n
  · have hp' := hp
    obtain ⟨⟨-, h2, h3, h4, -, -⟩, -⟩ := hp
    set r : ℝ := ((n : ℝ) + 1)⁻¹ with hr
    have hrpos : 0 < r := by positivity
    have hy : |(M.auxR1Shadow a).U (s p.1) + t * η p - (M.auxR1Shadow a).U (s p.1)| ≤
        r ^ 2 / 2 := by
      rw [add_sub_cancel_left, abs_mul]
      calc |t| * |η p| ≤ |t| * (C + 1) := by gcongr; linarith
        _ ≤ r ^ 2 / 2 := ht
    obtain ⟨hyJ, hUy, hgI, hgl⟩ := SignalModel.aux_gen_window H.std hrpos h2 h4 hy
    obtain ⟨hgJ, -⟩ := SignalModel.aux_gen_Uinv_spec hyJ
    have hgc := (SignalModel.aux_gen_mem_J.1 hgJ).1
    change M.c ≤ _ at hgc
    change s p.1 + r ≤ M.d + p.1 at h3
    refine ⟨hUy, ⟨hgc, by linarith [hgI.2]⟩, ?_, ?_, fun h => absurd hp' h, hgJ⟩
    · rw [add_sub_cancel_left, abs_mul] at hgl
      have : |t| * |η p| / r = ((n : ℝ) + 1) * (|t| * |η p|) := by
        rw [hr, div_inv_eq_mul]; ring
      linarith
    · rw [abs_le]; constructor <;> linarith [hgI.1, hgI.2]
  · have h0 : η p = 0 := hnp hp
    simp only [h0, mul_zero, add_zero]
    rw [SignalModel.aux_gen_Uinv_U H.std hsJ]
    exact ⟨rfl, hsI, by simp, by simp only [sub_self, abs_zero]; positivity, fun _ => rfl, hsJ⟩

-- (Internal helper, not a book item.)
lemma pert_aemeasurable {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) :
    AEMeasurable (fun p => SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) M.ν := by
  have hκ : AEMeasurable (fun p => (M.auxR1Shadow a).U (s p.1) + t * η p) M.ν :=
    (H.aemeas_H H.haA H.hsm).add (hηm.aemeasurable.const_mul t)
  have hmem : ∀ᵐ p ∂M.ν, (M.auxR1Shadow a).U (s p.1) + t * η p ∈
      (M.auxR1Shadow a).U '' SignalModel.auxGenJ (M.auxR1Shadow a) := by
    filter_upwards [H.pert_ae hC hn ht] with p hp
    refine ⟨_, hp.2.2.2.2.2, ?_⟩
    have := hp.1
    rw [SignalModel.AuxGenSetup.pert_apply] at this
    exact this
  exact SignalModel.aux_gen_aemeasurable_Uinv_comp H.std hκ hmem

-- (Internal helper, not a book item.)
lemma integrable_eta_f {η : ℝ × Y → ℝ} {C : ℝ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) {b : ℝ} (hb : b ∈ M.A) :
    Integrable (fun p => η p * M.f p.1 p.2 b) M.ν :=
  (H.hdens b hb).1.bdd_mul hηm (c := C) (hC.mono fun p hp => by rwa [Real.norm_eq_abs])

-- (Internal helper, not a book item.)
lemma Hw_bound (n : ℕ) {b : ℝ} (hb : b ∈ M.A) :
    ∃ L, 0 ≤ L ∧ ∀ w ∈ Icc M.c (M.d + ((n : ℝ) + 1) + 1),
      |deriv (fun w => M.H w b) w| ≤ L := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((H.hconc b hb).2.1.continuous.continuousOn (s := Icc M.c (M.d + ((n : ℝ) + 1) + 1)))
  refine ⟨max L 0, le_max_right _ _, fun w hw => ?_⟩
  have := hL w hw
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

-- (Internal helper, not a book item.)
lemma pert_diff_bound {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {b : ℝ} (hb : b ∈ M.A) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ w ∈ Icc M.c (M.d + ((n : ℝ) + 1) + 1), |deriv (fun w => M.H w b) w| ≤ L) :
    ∀ᵐ p ∂M.ν, |M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) b -
      M.H (s p.1) b| ≤ L * (((n : ℝ) + 1) * (|t| * C)) := by
  filter_upwards [H.pert_ae hC hn ht, hC, hn] with p hp hCp hnp
  by_cases hpg : p ∈ auxR1Good M s a D n
  · have hsI := good_s_mem hpg
    have hr : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    have hd := hp.2.2.2.1
    have hσI : SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 ∈
        Icc M.c (M.d + ((n : ℝ) + 1) + 1) := by
      rw [abs_le] at hd
      exact ⟨hp.2.1.1, by linarith [hsI.2, hd.2]⟩
    have hsI' : s p.1 ∈ Icc M.c (M.d + ((n : ℝ) + 1) + 1) :=
      ⟨hsI.1, by linarith [hsI.2]⟩
    refine (aux_r1_mvt (H.hconc b hb).1 hL hsI' hσI).trans ?_
    refine mul_le_mul_of_nonneg_left (hp.2.2.1.trans ?_) hL0
    gcongr
  · rw [hp.2.2.2.2.1 hpg, sub_self, abs_zero]
    have hC0' : 0 ≤ C := (abs_nonneg _).trans hCp
    positivity

-- (Internal helper, not a book item.)
lemma pert_inClass {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) :
    M.InClass (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) := by
  refine ⟨?_, fun b hb => ?_⟩
  · filter_upwards [H.pert_ae hC hn ht] with p hp using hp.2.1
  · obtain ⟨L, hL0, hL⟩ := H.Hw_bound n hb
    have hσm := H.pert_aemeasurable hηm hC hn ht
    have hdm : AEStronglyMeasurable (fun p =>
        M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) b - M.H (s p.1) b) M.ν :=
      ((H.aemeas_H hb hσm).sub (H.aemeas_H hb H.hsm)).aestronglyMeasurable
    have h1 : Integrable (fun p => (M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) b -
        M.H (s p.1) b) * M.f p.1 p.2 b) M.ν :=
      (H.hdens b hb).1.bdd_mul hdm (c := L * (((n : ℝ) + 1) * (|t| * C)))
        ((H.pert_diff_bound hC hn ht hb hL0 hL).mono fun p hp => by rwa [Real.norm_eq_abs])
    refine ((H.hsb.1.1.2 b hb).add h1).congr (Eventually.of_forall fun p => ?_)
    simp only [payoffOnly, Pi.add_apply]; ring

-- (Internal helper, not a book item.)
lemma pert_agentEU_a {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) :
    M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) a =
      M.agentEU (payoffOnly s) a + t * ∫ p, η p * M.f p.1 p.2 a ∂M.ν := by
  unfold agentEU
  have h1 : ∫ p, M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) a *
      M.f p.1 p.2 a ∂M.ν =
      ∫ p, (M.H (s p.1) a * M.f p.1 p.2 a + t * (η p * M.f p.1 p.2 a)) ∂M.ν := by
    refine integral_congr_ae ?_
    filter_upwards [H.pert_ae hC hn ht] with p hp
    rw [hp.1]; ring
  have hs' : Integrable (fun p => M.H (s p.1) a * M.f p.1 p.2 a) M.ν := H.hsb.1.1.2 a H.haA
  rw [h1, integral_add hs' ((H.integrable_eta_f hηm hC H.haA).const_mul t), integral_const_mul]
  simp only [payoffOnly]

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma pert_principal_ae {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ t, |t| ≤ τ → ∀ᵐ p ∂M.ν,
      |M.G (p.1 - SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) - M.G (p.1 - s p.1) +
        t * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p)| ≤ ε * |t| := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨δ, hδ, hexp⟩ := aux_gen_expansion H.hGconc.1 (H.hconc a H.haA).1
    H.hGconc.2.1.continuous (H.hconc a H.haA).2.1.continuous M.c (M.d + K) K
    (ε := ε / (K * (C + 1))) (by positivity)
  refine ⟨min (K⁻¹ ^ 2 / 2 / (C + 1)) (δ / (K * (C + 1))), by positivity, fun t ht => ?_⟩
  have hC1 : 0 < C + 1 := by linarith
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := ht.trans (min_le_left _ _)
    rwa [le_div_iff₀ hC1] at this
  have ht2 : K * (|t| * C) ≤ δ := by
    have := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    have h0 : K * (|t| * C) ≤ |t| * (K * (C + 1)) := by
      have := abs_nonneg t; nlinarith
    linarith
  filter_upwards [H.pert_ae hC hn ht1, hC, hn] with p hp hCp hnp
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσ
  by_cases hpg : p ∈ auxR1Good M s a D n
  · have hx := hpg.1.1
    have h5 := hpg.1.2.2.2.2.1
    have hUz : 0 < deriv (fun w => M.H w a) (s p.1) :=
      lt_of_lt_of_le (by positivity) (H.good_Hw_pos hpg)
    have hmz : SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * deriv (fun w => M.H w a) (s p.1) =
        deriv M.G (p.1 - s p.1) := by
      unfold SignalModel.auxGenMrs; change _ / deriv (fun w => M.H w a) (s p.1) * _ = _
      field_simp
      rfl
    have hzI : s p.1 ∈ Icc M.c (M.d + K) := good_s_mem hpg
    have hzz' : |σ p.1 p.2 - s p.1| ≤ δ := by
      refine hp.2.2.1.trans ?_
      calc K * (|t| * |η p|) ≤ K * (|t| * C) := by gcongr
        _ ≤ δ := ht2
    have key := hexp p.1 (s p.1) (σ p.1 p.2) (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1)
      hx hzI hzz' h5 hmz
    rw [hp.1, add_sub_cancel_left] at key
    have e : M.G (p.1 - σ p.1 p.2) - M.G (p.1 - s p.1) +
        t * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p) =
        M.G (p.1 - σ p.1 p.2) - M.G (p.1 - s p.1) +
          SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * (t * η p) := by ring
    rw [e]
    refine key.trans ?_
    calc ε / (K * (C + 1)) * |σ p.1 p.2 - s p.1|
        ≤ ε / (K * (C + 1)) * (K * (|t| * C)) := by
          gcongr
          calc |σ p.1 p.2 - s p.1| ≤ K * (|t| * |η p|) := hp.2.2.1
            _ ≤ K * (|t| * C) := by gcongr
      _ = ε * |t| * (C / (C + 1)) := by field_simp
      _ ≤ ε * |t| * 1 := by
          gcongr
          rw [div_le_one hC1]; linarith
      _ = ε * |t| := mul_one _
  · rw [hp.2.2.2.2.1 hpg, hnp hpg]
    simp only [sub_self, mul_zero, add_zero, abs_zero]
    positivity

-- (Internal helper, not a book item.)
lemma pert_principal {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 0, ∀ b ∈ M.A, Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν →
      Integrable (fun p => M.G (p.1 - SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) *
        M.f p.1 p.2 b) M.ν ∧
      |M.principalEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
        M.principalEU (payoffOnly s) b +
        t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 b ∂M.ν| ≤
          ε * |t| := by
  obtain ⟨τ, hτ, hR⟩ := H.pert_principal_ae hC0 hC hn hε
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  set τ₀ : ℝ := min τ (K⁻¹ ^ 2 / 2 / (C + 1)) with hτ₀
  have hτ₀pos : 0 < τ₀ := by positivity
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hτ₀pos) hτ₀pos] with t ht b hb hGs
  have hta : |t| ≤ τ₀ := abs_le.2 ⟨ht.1.le, ht.2.le⟩
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := hta.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have hRt := hR t (hta.trans (min_le_left _ _))
  have hσm := H.pert_aemeasurable hηm hC hn ht1
  have hGc : Continuous M.G := H.hGconc.1.continuous
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσ
  set mrs := fun x => SignalModel.auxGenMrs (M.auxR1Shadow a) s x with hmrs
  set R : ℝ × Y → ℝ := fun p => M.G (p.1 - σ p.1 p.2) - M.G (p.1 - s p.1) +
    t * (mrs p.1 * η p) with hRdef
  have hRm : AEStronglyMeasurable R M.ν := by
    have h1 : AEMeasurable (fun p : ℝ × Y => M.G (p.1 - σ p.1 p.2)) M.ν :=
      hGc.measurable.comp_aemeasurable (measurable_fst.aemeasurable.sub hσm)
    have h2 : AEMeasurable (fun p : ℝ × Y => M.G (p.1 - s p.1)) M.ν :=
      hGc.measurable.comp_aemeasurable (measurable_fst.aemeasurable.sub H.hsm)
    exact ((h1.sub h2).add ((H.aemeas_mrs.mul hηm.aemeasurable).const_mul t)).aestronglyMeasurable
  have hfb := (H.hdens b hb).1
  have hRf : Integrable (fun p => R p * M.f p.1 p.2 b) M.ν :=
    hfb.bdd_mul hRm (c := ε * |t|) (hRt.mono fun p hp => by rwa [Real.norm_eq_abs])
  have hmη : Integrable (fun p => mrs p.1 * η p * M.f p.1 p.2 b) M.ν := by
    refine hfb.bdd_mul (H.aemeas_mrs.mul hηm.aemeasurable).aestronglyMeasurable (c := K * C) ?_
    filter_upwards [hC, hn] with p hCp hnp
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hpg : p ∈ auxR1Good M s a D n
    · exact mul_le_mul hpg.1.2.2.2.2.1 hCp (abs_nonneg _) hKpos.le
    · rw [hnp hpg, abs_zero, mul_zero]; positivity
  have hpt : (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 b) = fun p =>
      M.G (p.1 - s p.1) * M.f p.1 p.2 b - t * (mrs p.1 * η p * M.f p.1 p.2 b) +
        R p * M.f p.1 p.2 b := by
    funext p; simp only [hRdef]; ring
  have hint : Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 b) M.ν := by
    rw [hpt]; exact (hGs.sub (hmη.const_mul t)).add hRf
  refine ⟨hint, ?_⟩
  have hP : M.principalEU σ b = M.principalEU (payoffOnly s) b -
      t * (∫ p, mrs p.1 * η p * M.f p.1 p.2 b ∂M.ν) +
        ∫ p, R p * M.f p.1 p.2 b ∂M.ν := by
    have hA : Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b -
        t * (mrs p.1 * η p * M.f p.1 p.2 b)) M.ν := hGs.sub (hmη.const_mul t)
    unfold principalEU
    rw [hpt, integral_add hA hRf, integral_sub hGs (hmη.const_mul t), integral_const_mul]
    rfl
  rw [hP]
  have e : M.principalEU (payoffOnly s) b - t * (∫ p, mrs p.1 * η p *
      M.f p.1 p.2 b ∂M.ν) + (∫ p, R p * M.f p.1 p.2 b ∂M.ν) - M.principalEU (payoffOnly s) b +
      t * ∫ p, mrs p.1 * η p * M.f p.1 p.2 b ∂M.ν =
      ∫ p, R p * M.f p.1 p.2 b ∂M.ν := by ring
  rw [e]
  have hbound : ∀ᵐ p ∂M.ν, ‖R p * M.f p.1 p.2 b‖ ≤ ε * |t| * M.f p.1 p.2 b := by
    filter_upwards [hRt, H.support hb] with p hp hfp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp]
    exact mul_le_mul_of_nonneg_right hp hfp.le
  have := norm_integral_le_of_norm_le (hfb.const_mul (ε * |t|)) hbound
  rw [integral_const_mul, (H.hdens b hb).2, mul_one, Real.norm_eq_abs] at this
  exact this

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_r1_unif_taylor {φ : ℝ → ℝ} (hd : Differentiable ℝ φ) (hc : Continuous (deriv φ))
    (lo hi : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ Icc lo hi, ∀ u : ℝ, |u| ≤ δ → |φ (z + u) - φ z - deriv φ z * u| ≤ ε * |u| := by
  have huc := (isCompact_Icc (a := lo - 1) (b := hi + 1)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min (δ₀ / 2) 1, by positivity, fun z hz u hu => ?_⟩
  have hu1 : |u| ≤ 1 := hu.trans (min_le_right _ _)
  have hu2 : |u| ≤ δ₀ / 2 := hu.trans (min_le_left _ _)
  set g : ℝ → ℝ := fun w => φ w - deriv φ z * w with hg
  have hgd : ∀ w, HasDerivAt g (deriv φ w - deriv φ z) w := fun w => by
    have := (hd w).hasDerivAt.sub ((hasDerivAt_id w).const_mul (deriv φ z))
    rw [mul_one] at this
    exact this
  have hsub : uIcc z (z + u) ⊆ Icc (lo - 1) (hi + 1) := by
    intro w hw
    rcases mem_uIcc.1 hw with h | h <;>
      constructor <;> linarith [hz.1, hz.2, (abs_le.1 hu1).1, (abs_le.1 hu1).2, h.1, h.2]
  have hzI : z ∈ Icc (lo - 1) (hi + 1) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hbound : ∀ w ∈ uIcc z (z + u), ‖deriv g w‖ ≤ ε := by
    intro w hw
    rw [(hgd w).deriv, Real.norm_eq_abs]
    have hwz : dist w z < δ₀ := by
      rw [Real.dist_eq]
      rcases mem_uIcc.1 hw with h | h
      · rw [abs_of_nonneg (by linarith [h.1])]; linarith [h.2, le_abs_self u]
      · rw [abs_of_nonpos (by linarith [h.2])]; linarith [h.1, neg_abs_le u]
    have := hδ₀' w (hsub hw) z hzI hwz
    rw [Real.dist_eq] at this
    exact this.le
  have key := (convex_uIcc z (z + u)).norm_image_sub_le_of_norm_deriv_le
    (fun w _ => (hgd w).differentiableAt) hbound (left_mem_uIcc) (right_mem_uIcc)
  simp only [hg, Real.norm_eq_abs, add_sub_cancel_left] at key
  have e : φ (z + u) - deriv φ z * (z + u) - (φ z - deriv φ z * z) =
      φ (z + u) - φ z - deriv φ z * u := by ring
  rwa [e] at key

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

-- (Internal helper, not a book item.)
noncomputable def auxR1Kappa (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a x : ℝ) : ℝ :=
  auxR1Beta M s a x / deriv (fun w => M.H w a) (s x)

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma aemeas_kappa : AEMeasurable (fun p : ℝ × Y => auxR1Kappa M s a p.1) M.ν :=
  H.aemeas_beta.div (H.aemeas_Hw H.haA H.hsm)

-- (Internal helper, not a book item.)
lemma good_kappa {n : ℕ} {p : ℝ × Y} (hp : p ∈ auxR1Good M s a D n) :
    |auxR1Kappa M s a p.1| ≤ ((n : ℝ) + 1) ^ 2 := by
  have hK : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hw := H.good_Hw_pos hp
  have hwpos : 0 < deriv (fun w => M.H w a) (s p.1) := lt_of_lt_of_le (by positivity) hw
  have hb : |auxR1Beta M s a p.1| ≤ (n : ℝ) + 1 := hp.2.1
  unfold auxR1Kappa
  rw [abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos]
  have : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) ^ 2 * deriv (fun w => M.H w a) (s p.1) := by
    have h1 : 1 ≤ ((n : ℝ) + 1) * deriv (fun w => M.H w a) (s p.1) := by
      have := mul_le_mul_of_nonneg_left hw hK.le
      rwa [mul_inv_cancel₀ hK.ne'] at this
    nlinarith
  linarith

-- (Internal helper, not a book item.)
lemma integrable_eta_icw {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) :
    Integrable (fun p => η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) M.ν := by
  have h1 : Integrable (fun p => η p * M.fa p.1 p.2 a) M.ν :=
    H.hreg.1.bdd_mul hηm (c := C) (hC.mono fun p hp => by rwa [Real.norm_eq_abs])
  have h2 : Integrable (fun p => (η p * auxR1Kappa M s a p.1) * M.f p.1 p.2 a) M.ν := by
    refine (H.hdens a H.haA).1.bdd_mul (hηm.mul H.aemeas_kappa.aestronglyMeasurable)
      (c := C * ((n : ℝ) + 1) ^ 2) ?_
    filter_upwards [hC, hn] with p hCp hnp
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hpg : p ∈ auxR1Good M s a D n
    · exact mul_le_mul hCp (H.good_kappa hpg) (abs_nonneg _) ((abs_nonneg _).trans hCp)
    · rw [hnp hpg, abs_zero, zero_mul]; have := (abs_nonneg _).trans hCp; positivity
  exact (h1.add h2).congr (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_r1_near_pt {t η u β Hw κ fb fa0 fa' Rem d K C U₀ ε₁ ε₂ : ℝ}
    (hK : 0 < K) (hC : |η| ≤ C) (hu : |u| ≤ U₀) (hU₀ : U₀ = K * (|t| * C))
    (hβ : |β| ≤ K) (hHw : K⁻¹ ≤ Hw) (hκ : κ = β / Hw)
    (hTay : |fb - fa0 - fa' * d| ≤ K * d ^ 2 * fa0) (hfa0 : 0 ≤ fa0) (hfb : 0 ≤ fb)
    (hUe : |t * η - Hw * u| ≤ ε₁ * |u|) (hε₁ : 0 ≤ ε₁)
    (hRem : |Rem| ≤ ε₂ * |u| * (2 * |u| + |d|)) (hε₂ : 0 ≤ ε₂) :
    |t * η * (fb - fa0 - d * fa') + d * (β * u) * (fb - fa0) + d * (β * u - t * η * κ) * fa0 +
        Rem * fb| ≤
      |t| * (K * C * d ^ 2 + K ^ 3 * C * |d| ^ 3 + K ^ 3 * C * ε₁ * |d|) * fa0 +
        K ^ 2 * C * |t| * d ^ 2 * |fa'| + ε₂ * U₀ * (2 * U₀ + |d|) * fb := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have hU0 : 0 ≤ U₀ := (abs_nonneg _).trans hu
  have hHwpos : 0 < Hw := lt_of_lt_of_le (inv_pos.2 hK) hHw
  have hHwinv : Hw⁻¹ ≤ K := by
    rw [inv_le_comm₀ hHwpos hK]; exact hHw
  -- term A
  have hA : |t * η * (fb - fa0 - d * fa')| ≤ |t| * (K * C * d ^ 2) * fa0 := by
    rw [abs_mul, abs_mul]
    have e : fb - fa0 - d * fa' = fb - fa0 - fa' * d := by ring
    rw [e]
    calc |t| * |η| * |fb - fa0 - fa' * d| ≤ |t| * C * (K * d ^ 2 * fa0) := by
          gcongr
      _ = |t| * (K * C * d ^ 2) * fa0 := by ring
  -- term B
  have hfdiff : |fb - fa0| ≤ |fa'| * |d| + K * d ^ 2 * fa0 := by
    have h1 : fb - fa0 = (fb - fa0 - fa' * d) + fa' * d := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]; linarith
  have hB : |d * (β * u) * (fb - fa0)| ≤
      K ^ 2 * C * |t| * d ^ 2 * |fa'| + |t| * (K ^ 3 * C * |d| ^ 3) * fa0 := by
    rw [abs_mul, abs_mul, abs_mul]
    have hβu : |β| * |u| ≤ K * U₀ := mul_le_mul hβ hu (abs_nonneg _) hK.le
    calc |d| * (|β| * |u|) * |fb - fa0| ≤ |d| * (K * U₀) * (|fa'| * |d| + K * d ^ 2 * fa0) := by
          gcongr
      _ = K ^ 2 * C * |t| * d ^ 2 * |fa'| + |t| * (K ^ 3 * C * |d| ^ 3) * fa0 := by
          rw [hU₀]
          have : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
          rw [this]; ring
  -- term C
  have hCt : |d * (β * u - t * η * κ) * fa0| ≤ |t| * (K ^ 3 * C * ε₁ * |d|) * fa0 := by
    have e : β * u - t * η * κ = -(β * Hw⁻¹) * (t * η - Hw * u) := by
      rw [hκ]; field_simp; ring
    rw [abs_mul, abs_mul, abs_of_nonneg hfa0, e, abs_mul, abs_neg, abs_mul,
      abs_of_pos (inv_pos.2 hHwpos)]
    have h1 : |β| * Hw⁻¹ ≤ K * K := mul_le_mul hβ hHwinv (inv_pos.2 hHwpos).le hK.le
    have h2 : |t * η - Hw * u| ≤ ε₁ * U₀ :=
      hUe.trans (mul_le_mul_of_nonneg_left hu hε₁)
    calc |d| * (|β| * Hw⁻¹ * |t * η - Hw * u|) * fa0 ≤ |d| * (K * K * (ε₁ * U₀)) * fa0 := by
          gcongr
      _ = |t| * (K ^ 3 * C * ε₁ * |d|) * fa0 := by rw [hU₀]; ring
  -- term D
  have hD : |Rem * fb| ≤ ε₂ * U₀ * (2 * U₀ + |d|) * fb := by
    rw [abs_mul, abs_of_nonneg hfb]
    refine mul_le_mul_of_nonneg_right (hRem.trans ?_) hfb
    gcongr
  have t1 := abs_add_le (t * η * (fb - fa0 - d * fa') + d * (β * u) * (fb - fa0) +
    d * (β * u - t * η * κ) * fa0) (Rem * fb)
  have t2 := abs_add_le (t * η * (fb - fa0 - d * fa') + d * (β * u) * (fb - fa0))
    (d * (β * u - t * η * κ) * fa0)
  have t3 := abs_add_le (t * η * (fb - fa0 - d * fa')) (d * (β * u) * (fb - fa0))
  linarith

-- (Internal helper, not a book item.)
lemma aux_r1_near_final {K C F₁ ε ε₁ ε₂ t d : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (hε : 0 < ε) (hε₂ : 0 ≤ ε₂) (h1 : K ^ 3 * C * ε₁ ≤ ε / 3)
    (h2 : ε₂ * (K * C * (2 * K * C + 1)) ≤ ε / 3)
    (h3 : (K * C + K ^ 3 * C + K ^ 2 * C * F₁) * |d| ≤ ε / 3) (hd : |d| ≤ 1) :
    |t| * (K * C * d ^ 2 + K ^ 3 * C * |d| ^ 3 + K ^ 3 * C * ε₁ * |d|) * 1 +
        K ^ 2 * C * |t| * d ^ 2 * F₁ + ε₂ * (K * (|t| * C)) * (2 * (K * (|t| * C)) + |d|) * 1 ≤
      ε * |t| * (|t| + |d|) := by
  set T := |t| with hT
  set e := |d| with he
  have hT0 : 0 ≤ T := abs_nonneg _
  have he0 : 0 ≤ e := abs_nonneg _
  have hd2 : d ^ 2 = e ^ 2 := (sq_abs d).symm
  rw [hd2]
  have he2 : e ^ 2 ≤ e := by nlinarith
  have he3 : e ^ 3 ≤ e ^ 2 := by nlinarith
  have hKC : 0 ≤ K * C := mul_nonneg hK.le hC
  have hK3C : 0 ≤ K ^ 3 * C := by positivity
  have hK2C : 0 ≤ K ^ 2 * C := by positivity
  have P1 : T * (K * C * e ^ 2 + K ^ 3 * C * e ^ 3 + K ^ 3 * C * ε₁ * e) * 1 +
      K ^ 2 * C * T * e ^ 2 * F₁ ≤ T * e * (ε / 3 + ε / 3) := by
    have i1 : K * C * e ^ 2 + K ^ 3 * C * e ^ 3 + K ^ 2 * C * e ^ 2 * F₁ ≤
        e * ((K * C + K ^ 3 * C + K ^ 2 * C * F₁) * e) := by
      have a1 : K ^ 3 * C * e ^ 3 ≤ K ^ 3 * C * e ^ 2 := mul_le_mul_of_nonneg_left he3 hK3C
      nlinarith
    have i2 : e * ((K * C + K ^ 3 * C + K ^ 2 * C * F₁) * e) ≤ e * (ε / 3) :=
      mul_le_mul_of_nonneg_left h3 he0
    have i3 : K ^ 3 * C * ε₁ * e ≤ e * (ε / 3) := by nlinarith
    have : T * (K * C * e ^ 2 + K ^ 3 * C * e ^ 3 + K ^ 3 * C * ε₁ * e) * 1 +
        K ^ 2 * C * T * e ^ 2 * F₁ =
        T * ((K * C * e ^ 2 + K ^ 3 * C * e ^ 3 + K ^ 2 * C * e ^ 2 * F₁) +
          K ^ 3 * C * ε₁ * e) := by ring
    rw [this]
    have := add_le_add (i1.trans i2) i3
    calc _ ≤ T * (e * (ε / 3) + e * (ε / 3)) := mul_le_mul_of_nonneg_left this hT0
      _ = T * e * (ε / 3 + ε / 3) := by ring
  have P2 : ε₂ * (K * (T * C)) * (2 * (K * (T * C)) + e) * 1 ≤ ε / 3 * (T * (T + e)) := by
    have i1 : 2 * (K * (T * C)) + e ≤ (2 * K * C + 1) * (T + e) := by nlinarith
    have i2 : ε₂ * (K * (T * C)) * (2 * (K * (T * C)) + e) ≤
        ε₂ * (K * (T * C)) * ((2 * K * C + 1) * (T + e)) :=
      mul_le_mul_of_nonneg_left i1 (by positivity)
    have i3 : ε₂ * (K * (T * C)) * ((2 * K * C + 1) * (T + e)) =
        (ε₂ * (K * C * (2 * K * C + 1))) * (T * (T + e)) := by ring
    have i4 : (ε₂ * (K * C * (2 * K * C + 1))) * (T * (T + e)) ≤ ε / 3 * (T * (T + e)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  have P3 : T * e * (ε / 3 + ε / 3) ≤ 2 * (ε / 3) * (T * (T + e)) := by
    have q1 : T * e ≤ T * (T + e) := by nlinarith
    have q2 : 0 ≤ 2 * (ε / 3) := by positivity
    calc T * e * (ε / 3 + ε / 3) = 2 * (ε / 3) * (T * e) := by ring
      _ ≤ 2 * (ε / 3) * (T * (T + e)) := mul_le_mul_of_nonneg_left q1 q2
  nlinarith

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_r1_frac_le {X ε : ℝ} (hX : 0 ≤ X) (hε : 0 < ε) : X * (ε / (3 * (X + 1))) ≤ ε / 3 := by
  calc X * (ε / (3 * (X + 1))) = ε / 3 * (X / (X + 1)) := by field_simp
    _ ≤ ε / 3 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith))
        (by positivity)
    _ = ε / 3 := mul_one _

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma agentEU_sub {σ : ℝ → Y → ℝ} (hσ : M.InClass σ) {b : ℝ} (hb : b ∈ M.A) :
    M.agentEU σ b - M.agentEU (payoffOnly s) b =
      ∫ p, (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b ∂M.ν := by
  unfold agentEU
  rw [← integral_sub (hσ.2 b hb) (H.hsb.1.1.2 b hb)]
  congr 1; funext p; simp only [payoffOnly]; ring

-- (Internal helper, not a book item.)
lemma near_expansion {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0, ∃ ρ > 0, ∀ t, |t| ≤ t₀ → ∀ b ∈ M.A, |b - a| ≤ ρ →
      |(M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
          M.agentEU (payoffOnly s) b) -
        (M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) a -
          M.agentEU (payoffOnly s) a) -
        t * (b - a) * ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν| ≤
        ε * |t| * (|t| + |b - a|) := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  set F₁ : ℝ := ∫ p, |M.fa p.1 p.2 a| ∂M.ν with hF₁
  have hF₁0 : 0 ≤ F₁ := integral_nonneg fun _ => abs_nonneg _
  have hK3C : 0 ≤ K ^ 3 * C := by positivity
  set ε₁ : ℝ := ε / (3 * (K ^ 3 * C + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have h1 : K ^ 3 * C * ε₁ ≤ ε / 3 := aux_r1_frac_le hK3C hε
  set B : ℝ := K * C * (2 * K * C + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  set ε₂ : ℝ := ε / (3 * (B + 1)) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  have h2 : ε₂ * B ≤ ε / 3 := by rw [mul_comm]; exact aux_r1_frac_le hB0 hε
  set X : ℝ := K * C + K ^ 3 * C + K ^ 2 * C * F₁ with hX
  have hX0 : 0 ≤ X := by positivity
  set ρ₃ : ℝ := ε / (3 * (X + 1)) with hρ₃
  have hρ₃0 : 0 < ρ₃ := by positivity
  obtain ⟨δ', hδ', hTay⟩ := aux_r1_unif_taylor (φ := fun w => M.H w a) (H.hconc a H.haA).1
    (H.hconc a H.haA).2.1.continuous M.c (M.d + K) hε₁0
  obtain ⟨τ, hτ, hRem⟩ := H.T_rem n hε₂0
  refine ⟨min (K⁻¹ ^ 2 / 2 / (C + 1)) (min (τ / (2 * (K * C + 1))) (δ' / (K * C + 1))),
    by positivity, min (min (K⁻¹ / 2) (τ / 2)) (min 1 ρ₃), by positivity, ?_⟩
  intro t ht b hb hab
  have hC1 : 0 < C + 1 := by linarith
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := ht.trans (min_le_left _ _)
    rwa [le_div_iff₀ hC1] at this
  have hKC1 : 0 < K * C + 1 := by positivity
  have hKCt : K * (|t| * C) ≤ (K * C + 1) * |t| := by nlinarith [abs_nonneg t]
  have hU1 : K * (|t| * C) < τ := by
    have := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hU2 : K * (|t| * C) ≤ δ' := by
    have := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hKC1] at this
    linarith
  have hab1 : |b - a| < K⁻¹ := by
    have := hab.trans ((min_le_left _ _).trans (min_le_left _ _))
    have : 0 < K⁻¹ := inv_pos.2 hKpos
    linarith
  have hab2 : |b - a| < τ := by
    have := hab.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hab3 : |b - a| ≤ 1 := hab.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hab4 : |b - a| ≤ ρ₃ := hab.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h3 : X * |b - a| ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left hab4 hX0).trans (aux_r1_frac_le hX0 hε)
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσdef
  have hσc := H.pert_inClass hηm hC hn ht1
  set d : ℝ := b - a with hd
  set U₀ : ℝ := K * (|t| * C) with hU₀
  rw [H.agentEU_sub hσc hb, H.pert_agentEU_a hηm hC hn ht1, add_sub_cancel_left]
  set ℓ : ℝ := ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν with hℓ
  -- integrands
  have iD : Integrable (fun p => (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b) M.ν := by
    have := (hσc.2 b hb).sub (H.hsb.1.1.2 b hb)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, payoffOnly]; ring
  have iA : Integrable (fun p => η p * M.f p.1 p.2 a) M.ν := H.integrable_eta_f hηm hC H.haA
  have iL : Integrable (fun p => η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a))
      M.ν := H.integrable_eta_icw hηm hC hn
  set I : ℝ × Y → ℝ := fun p => (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b -
    t * (η p * M.f p.1 p.2 a) -
    t * d * (η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) with hIdef
  have hIint : ∫ p, I p ∂M.ν = (∫ p, (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b ∂M.ν) -
      t * (∫ p, η p * M.f p.1 p.2 a ∂M.ν) - t * d * ℓ := by
    have iDA : Integrable (fun p => (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b -
        t * (η p * M.f p.1 p.2 a)) M.ν := iD.sub (iA.const_mul t)
    have iLt : Integrable (fun p => t * d * (η p * (M.fa p.1 p.2 a +
        auxR1Kappa M s a p.1 * M.f p.1 p.2 a))) M.ν := iL.const_mul (t * d)
    have iAt : Integrable (fun p => t * (η p * M.f p.1 p.2 a)) M.ν := iA.const_mul t
    simp only [hIdef]
    rw [integral_sub iDA iLt, integral_sub iD iAt, integral_const_mul, integral_const_mul]
  rw [← hIint]
  -- the dominating function
  set c₁ : ℝ := |t| * (K * C * d ^ 2 + K ^ 3 * C * |d| ^ 3 + K ^ 3 * C * ε₁ * |d|) with hc₁
  set c₂ : ℝ := K ^ 2 * C * |t| * d ^ 2 with hc₂
  set c₃ : ℝ := ε₂ * U₀ * (2 * U₀ + |d|) with hc₃
  have ig : Integrable (fun p => c₁ * M.f p.1 p.2 a + c₂ * |M.fa p.1 p.2 a| +
      c₃ * M.f p.1 p.2 b) M.ν :=
    ((((H.hdens a H.haA).1.const_mul c₁).add (H.hreg.1.abs.const_mul c₂))).add
      ((H.hdens b hb).1.const_mul c₃)
  have hgint : ∫ p, (c₁ * M.f p.1 p.2 a + c₂ * |M.fa p.1 p.2 a| + c₃ * M.f p.1 p.2 b) ∂M.ν =
      c₁ * 1 + c₂ * F₁ + c₃ * 1 := by
    have j1 : Integrable (fun p => c₁ * M.f p.1 p.2 a) M.ν := (H.hdens a H.haA).1.const_mul c₁
    have j2 : Integrable (fun p => c₂ * |M.fa p.1 p.2 a|) M.ν := H.hreg.1.abs.const_mul c₂
    have j3 : Integrable (fun p => c₃ * M.f p.1 p.2 b) M.ν := (H.hdens b hb).1.const_mul c₃
    have j12 : Integrable (fun p => c₁ * M.f p.1 p.2 a + c₂ * |M.fa p.1 p.2 a|) M.ν := j1.add j2
    rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_const_mul, (H.hdens a H.haA).2, (H.hdens b hb).2]
  have hc0 : 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ := ⟨by positivity, by positivity, by positivity⟩
  have hbound : ∀ᵐ p ∂M.ν, ‖I p‖ ≤ c₁ * M.f p.1 p.2 a + c₂ * |M.fa p.1 p.2 a| +
      c₃ * M.f p.1 p.2 b := by
    filter_upwards [H.pert_ae hC hn ht1, hC, hn, H.support H.haA, H.support hb] with
      p hp hCp hnp hfa hfb
    rw [Real.norm_eq_abs]
    by_cases hpg : p ∈ auxR1Good M s a D n
    · set u : ℝ := σ p.1 p.2 - s p.1 with hu
      have hσu : σ p.1 p.2 = s p.1 + u := by rw [hu]; ring
      have hu0 : |u| ≤ U₀ := hp.2.2.1.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCp (abs_nonneg t)) hKpos.le)
      have hHa : M.H (s p.1 + u) a = M.H (s p.1) a + t * η p := by rw [← hσu]; exact hp.1
      have hUe : |t * η p - deriv (fun w => M.H w a) (s p.1) * u| ≤ ε₁ * |u| := by
        have := hTay (s p.1) (good_s_mem hpg) u (hu0.trans hU2)
        rw [hHa] at this
        have e : M.H (s p.1) a + t * η p - M.H (s p.1) a -
            deriv (fun w => M.H w a) (s p.1) * u =
            t * η p - deriv (fun w => M.H w a) (s p.1) * u := by ring
        rwa [e] at this
      have hR := hRem p hpg.2.2 u b hb (lt_of_le_of_lt hu0 hU1) hab2
      have hTf := H.good_taylor hpg hb hab1
      have hKinv : K⁻¹ ≤ deriv (fun w => M.H w a) (s p.1) := H.good_Hw_pos hpg
      have hβ : |auxR1Beta M s a p.1| ≤ K := hpg.2.1
      have key := aux_r1_near_pt (t := t) (η := η p) (u := u) (β := auxR1Beta M s a p.1)
        (Hw := deriv (fun w => M.H w a) (s p.1)) (κ := auxR1Kappa M s a p.1)
        (fb := M.f p.1 p.2 b) (fa0 := M.f p.1 p.2 a) (fa' := M.fa p.1 p.2 a)
        (Rem := auxR1Rem M s a p.1 u b) (d := d) hKpos hCp hu0 hU₀ hβ hKinv rfl hTf hfa.le
        hfb.le hUe hε₁0.le hR hε₂0.le
      have hid : I p = t * η p * (M.f p.1 p.2 b - M.f p.1 p.2 a - d * M.fa p.1 p.2 a) +
          d * (auxR1Beta M s a p.1 * u) * (M.f p.1 p.2 b - M.f p.1 p.2 a) +
          d * (auxR1Beta M s a p.1 * u - t * η p * auxR1Kappa M s a p.1) * M.f p.1 p.2 a +
          auxR1Rem M s a p.1 u b * M.f p.1 p.2 b := by
        simp only [hIdef, auxR1Rem]
        rw [hσu, hd]
        linear_combination (M.f p.1 p.2 b) * hHa
      rw [hid]
      refine key.trans (le_of_eq ?_)
      rw [hc₁, hc₂, hc₃]
    · have hη0 : η p = 0 := hnp hpg
      have hσ0 : σ p.1 p.2 = s p.1 := hp.2.2.2.2.1 hpg
      have : I p = 0 := by simp only [hIdef, hη0, hσ0]; ring
      rw [this, abs_zero]
      have := hfa.le; have := hfb.le
      positivity
  refine (norm_integral_le_of_norm_le ig hbound).trans ?_
  rw [hgint]
  have := aux_r1_near_final (F₁ := F₁) (t := t) (d := d) hKpos hC0 hε hε₂0.le h1
    (by rw [← hB]; exact h2) h3 hab3
  rw [hc₁, hc₂, hc₃, hU₀]
  exact this

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979
