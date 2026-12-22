/-
Holmström (1979), "Moral Hazard and Observability": *Remarks:* (1), printed p. 86. Full reference:
`papers/README.md`.
-/
import Papers.Holmstrom1979.NonseparablePerturbation

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_r1_concave_gain {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ univ φ) (hd : Differentiable ℝ φ)
    {z u v L₀ : ℝ} (hv : 0 < v) (h1 : L₀ ≤ φ (z - v)) (h2 : L₀ ≤ φ (z + v)) :
    φ (z + u) - φ z ≤ |u| * v⁻¹ * (φ z - L₀) := by
  have t0 := aux_gen_tangent_le hφ hd z (z + u)
  have t1 := aux_gen_tangent_le hφ hd z (z - v)
  have t2 := aux_gen_tangent_le hφ hd z (z + v)
  have hvi : 0 < v⁻¹ := inv_pos.2 hv
  rw [add_sub_cancel_left] at t0 t2
  have e1 : z - v - z = -v := by ring
  rw [e1] at t1
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have : deriv φ z * v ≤ φ z - L₀ := by linarith
    have h3 : deriv φ z ≤ v⁻¹ * (φ z - L₀) := by
      rw [le_inv_mul_iff₀ hv]; linarith
    have := mul_le_mul_of_nonneg_left h3 hu
    linarith
  · rw [abs_of_neg hu]
    have : -(deriv φ z) * v ≤ φ z - L₀ := by linarith
    have h3 : -(deriv φ z) ≤ v⁻¹ * (φ z - L₀) := by
      rw [le_inv_mul_iff₀ hv]; linarith
    have := mul_le_mul_of_nonneg_left h3 (neg_nonneg.2 hu.le)
    nlinarith

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma phi_taylor {ψ : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hψm : AEStronglyMeasurable ψ M.ν)
    (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |ψ p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → ψ p = 0) {b : ℝ} (hb : b ∈ M.A)
    (hab : |b - a| < ((n : ℝ) + 1)⁻¹) :
    |(∫ p, ψ p * M.f p.1 p.2 b ∂M.ν) - (∫ p, ψ p * M.f p.1 p.2 a ∂M.ν) -
      (∫ p, ψ p * M.fa p.1 p.2 a ∂M.ν) * (b - a)| ≤ ((n : ℝ) + 1) * C * (b - a) ^ 2 := by
  have hi1 := H.integrable_eta_f hψm hC hb
  have hi2 := H.integrable_eta_f hψm hC H.haA
  have hi3 : Integrable (fun p => ψ p * M.fa p.1 p.2 a) M.ν :=
    H.hreg.1.bdd_mul hψm (c := C) (hC.mono fun p hp => by rwa [Real.norm_eq_abs])
  have e : (∫ p, ψ p * M.f p.1 p.2 b ∂M.ν) - (∫ p, ψ p * M.f p.1 p.2 a ∂M.ν) -
      (∫ p, ψ p * M.fa p.1 p.2 a ∂M.ν) * (b - a) =
      ∫ p, ψ p * (M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)) ∂M.ν := by
    have hi12 : Integrable (fun p => ψ p * M.f p.1 p.2 b - ψ p * M.f p.1 p.2 a) M.ν :=
      hi1.sub hi2
    have hi3' : Integrable (fun p => ψ p * M.fa p.1 p.2 a * (b - a)) M.ν := hi3.mul_const _
    rw [← integral_sub hi1 hi2, ← integral_mul_const, ← integral_sub hi12 hi3']
    congr 1; funext p; ring
  rw [e]
  have hfa := (H.hdens a H.haA).1
  have hbound : ∀ᵐ p ∂M.ν, ‖ψ p * (M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a))‖ ≤
      C * (((n : ℝ) + 1) * (b - a) ^ 2) * M.f p.1 p.2 a := by
    filter_upwards [hC, hn, H.support H.haA] with p hCp hnp hfp
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hpg : p ∈ auxR1Good M s a D n
    · have ht := H.good_taylor hpg hb hab
      calc |ψ p| * |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)|
          ≤ C * (((n : ℝ) + 1) * (b - a) ^ 2 * M.f p.1 p.2 a) :=
            mul_le_mul hCp ht (abs_nonneg _) hC0
        _ = C * (((n : ℝ) + 1) * (b - a) ^ 2) * M.f p.1 p.2 a := by ring
    · rw [hnp hpg, abs_zero, zero_mul]; positivity
  have := norm_integral_le_of_norm_le (hfa.const_mul (C * (((n : ℝ) + 1) * (b - a) ^ 2))) hbound
  rw [integral_const_mul, (H.hdens a H.haA).2, mul_one, Real.norm_eq_abs] at this
  calc _ ≤ C * (((n : ℝ) + 1) * (b - a) ^ 2) := this
    _ = ((n : ℝ) + 1) * C * (b - a) ^ 2 := by ring

-- (Internal helper, not a book item.)
lemma phi_abs_le {ψ : ℝ × Y → ℝ} {C : ℝ} (hC : ∀ᵐ p ∂M.ν, |ψ p| ≤ C) {b : ℝ} (hb : b ∈ M.A) :
    |∫ p, ψ p * M.f p.1 p.2 b ∂M.ν| ≤ C := by
  have hfb := (H.hdens b hb).1
  have hbound : ∀ᵐ p ∂M.ν, ‖ψ p * M.f p.1 p.2 b‖ ≤ C * M.f p.1 p.2 b := by
    filter_upwards [hC, H.support hb] with p hp hfp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp]
    exact mul_le_mul_of_nonneg_right hp hfp.le
  have := norm_integral_le_of_norm_le (hfb.const_mul C) hbound
  rwa [integral_const_mul, (H.hdens b hb).2, mul_one, Real.norm_eq_abs] at this

-- (Internal helper, not a book item.)
lemma good_H_mono {n : ℕ} {p : ℝ × Y} (hp : p ∈ auxR1Good M s a D n) :
    MonotoneOn (fun w => M.H w a) (Iic (s p.1 + ((n : ℝ) + 1)⁻¹)) := by
  obtain ⟨⟨-, -, -, h4, -⟩, -⟩ := hp
  change ((n : ℝ) + 1)⁻¹ ≤ deriv (fun w => M.H w a) (s p.1 + ((n : ℝ) + 1)⁻¹) at h4
  have hanti := (SignalModel.aux_strictAnti_deriv_U H.std).antitone
  refine monotoneOn_of_deriv_nonneg (convex_Iic _) (H.hconc a H.haA).1.continuous.continuousOn
    (H.hconc a H.haA).1.differentiableOn fun w hw => ?_
  rw [interior_Iic] at hw
  have := hanti (le_of_lt hw)
  change deriv (fun w => M.H w a) (s p.1 + ((n : ℝ) + 1)⁻¹) ≤ deriv (fun w => M.H w a) w at this
  have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  linarith

-- (Internal helper, not a book item.)
lemma far_below {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {b : ℝ} (hb : b ∈ M.A) (hba : b < a) :
    M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b ≤
      M.agentEU (payoffOnly s) b +
        ((n : ℝ) + 1) ^ 2 * C * |t| * (M.agentEU (payoffOnly s) a - M.H M.c a) := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσdef
  have hσc := H.pert_inClass hηm hC hn ht
  have hanti := M.aux_r1_strictAntiOn H.hA H.hH2
  have hHc := M.aux_r1_H_ge_c H.hconc H.haA H.hband H.hH1
  have hHs : ∀ᵐ p ∂M.ν, M.H M.c a ≤ M.H (s p.1) b := by
    filter_upwards [hHc] with p hp
    exact hp.trans (hanti (s p.1) hb H.haA hba).le
  have iS : Integrable (fun p => (M.H (s p.1) b - M.H M.c a) * M.f p.1 p.2 b) M.ν := by
    have := (H.hsb.1.1.2 b hb).sub ((H.hdens b hb).1.const_mul (M.H M.c a))
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, payoffOnly]; ring
  have iD : Integrable (fun p => (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b) M.ν := by
    have := (hσc.2 b hb).sub (H.hsb.1.1.2 b hb)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, payoffOnly]; ring
  have hpt : ∀ᵐ p ∂M.ν, (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b ≤
      K ^ 2 * C * |t| * ((M.H (s p.1) b - M.H M.c a) * M.f p.1 p.2 b) := by
    filter_upwards [H.pert_ae hC hn ht, hC, hn, H.support hb, hHs, hHc] with p hp hCp hnp hfb
      hHsp hHcp
    have hR0 : 0 ≤ K ^ 2 * C * |t| * ((M.H (s p.1) b - M.H M.c a) * M.f p.1 p.2 b) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) hfb.le)
    by_cases hpg : p ∈ auxR1Good M s a D n
    · set u : ℝ := σ p.1 p.2 - s p.1 with hu
      have hσu : σ p.1 p.2 = s p.1 + u := by rw [hu]; ring
      have hu0 : |u| ≤ K * (|t| * C) := hp.2.2.1.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCp (abs_nonneg t)) hKpos.le)
      have hmono := H.good_H_mono hpg
      have hsc : M.c + K⁻¹ ≤ s p.1 := hpg.1.2.1
      have hKi : 0 < K⁻¹ := inv_pos.2 hKpos
      have hl : M.H M.c a ≤ M.H (s p.1 - K⁻¹) a :=
        hmono (by simp only [mem_Iic]; linarith) (by simp only [mem_Iic]; linarith)
          (by linarith)
      have hr : M.H M.c a ≤ M.H (s p.1 + K⁻¹) a :=
        hmono (by simp only [mem_Iic]; linarith) (by simp only [mem_Iic]; linarith)
          (by linarith)
      have hl' : M.H M.c a ≤ M.H (s p.1 - K⁻¹) b := hl.trans (hanti _ hb H.haA hba).le
      have hr' : M.H M.c a ≤ M.H (s p.1 + K⁻¹) b := hr.trans (hanti _ hb H.haA hba).le
      have key := aux_r1_concave_gain (M.aux_r1_concaveOn H.hconc hb) (H.hconc b hb).1
        (u := u) hKi hl' hr'
      rw [inv_inv] at key
      rw [hσu]
      have h1 : M.H (s p.1 + u) b - M.H (s p.1) b ≤
          K ^ 2 * C * |t| * (M.H (s p.1) b - M.H M.c a) := by
        refine key.trans ?_
        have : |u| * K ≤ K * (|t| * C) * K := mul_le_mul_of_nonneg_right hu0 hKpos.le
        have h0 : 0 ≤ M.H (s p.1) b - M.H M.c a := by linarith
        calc |u| * K * (M.H (s p.1) b - M.H M.c a) ≤ K * (|t| * C) * K *
              (M.H (s p.1) b - M.H M.c a) := mul_le_mul_of_nonneg_right this h0
          _ = K ^ 2 * C * |t| * (M.H (s p.1) b - M.H M.c a) := by ring
      have := mul_le_mul_of_nonneg_right h1 hfb.le
      linarith
    · have h0 : σ p.1 p.2 = s p.1 := hp.2.2.2.2.1 hpg
      rw [h0, sub_self, zero_mul]; exact hR0
  have hmono := integral_mono_ae iD (iS.const_mul (K ^ 2 * C * |t|)) hpt
  rw [integral_const_mul] at hmono
  rw [← H.agentEU_sub hσc hb] at hmono
  have e : ∫ p, (M.H (s p.1) b - M.H M.c a) * M.f p.1 p.2 b ∂M.ν =
      M.agentEU (payoffOnly s) b - M.H M.c a := by
    have i1 : Integrable (fun p => M.H (s p.1) b * M.f p.1 p.2 b) M.ν := H.hsb.1.1.2 b hb
    have i2 : Integrable (fun p => M.H M.c a * M.f p.1 p.2 b) M.ν :=
      (H.hdens b hb).1.const_mul _
    have : (fun p : ℝ × Y => (M.H (s p.1) b - M.H M.c a) * M.f p.1 p.2 b) =
        fun p : ℝ × Y => M.H (s p.1) b * M.f p.1 p.2 b - M.H M.c a * M.f p.1 p.2 b := by
      funext p; ring
    rw [this, integral_sub i1 i2, integral_const_mul, (H.hdens b hb).2, mul_one]
    rfl
  rw [e] at hmono
  have hle : M.agentEU (payoffOnly s) b ≤ M.agentEU (payoffOnly s) a := H.hsb.1.2.2.2.2 b hb
  have hK2 : 0 ≤ K ^ 2 * C * |t| := by positivity
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right hle (M.H M.c a)) hK2
  linarith

-- (Internal helper, not a book item.)
lemma delta_abs_le {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {b : ℝ} (hb : b ∈ M.A) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ w ∈ Icc M.c (M.d + ((n : ℝ) + 1) + 1), |deriv (fun w => M.H w b) w| ≤ L) :
    |M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
      M.agentEU (payoffOnly s) b| ≤ L * (((n : ℝ) + 1) * (|t| * C)) := by
  rw [H.agentEU_sub (H.pert_inClass hηm hC hn ht) hb]
  have hbound : ∀ᵐ p ∂M.ν, ‖(M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) b -
      M.H (s p.1) b) * M.f p.1 p.2 b‖ ≤ L * (((n : ℝ) + 1) * (|t| * C)) * M.f p.1 p.2 b := by
    filter_upwards [H.pert_diff_bound hC hn ht hb hL0 hL, H.support hb] with p hp hfp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp]
    exact mul_le_mul_of_nonneg_right hp hfp.le
  have := norm_integral_le_of_norm_le ((H.hdens b hb).1.const_mul _) hbound
  rwa [integral_const_mul, (H.hdens b hb).2, mul_one, Real.norm_eq_abs] at this

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_r1_split_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {g g0 F F0 : X → ℝ}
    {C : ℝ} (hgF : Integrable (fun x => g x * F x) μ) (hgF0 : Integrable (fun x => g x * F0 x) μ)
    (hg0F0 : Integrable (fun x => g0 x * F0 x) μ) (hF : Integrable F μ) (hF0 : Integrable F0 μ)
    (hg : ∀ᵐ x ∂μ, |g x| ≤ C) :
    |∫ x, g x * F x ∂μ - ∫ x, g0 x * F0 x ∂μ| ≤
      C * ∫ x, |F x - F0 x| ∂μ + |∫ x, (g x - g0 x) * F0 x ∂μ| := by
  have e1 : ∫ x, g x * F x ∂μ - ∫ x, g0 x * F0 x ∂μ =
      ∫ x, g x * (F x - F0 x) ∂μ + ∫ x, (g x - g0 x) * F0 x ∂μ := by
    have h1 : ∫ x, g x * (F x - F0 x) ∂μ = ∫ x, g x * F x ∂μ - ∫ x, g x * F0 x ∂μ := by
      rw [← integral_sub hgF hgF0]; congr 1; ext x; ring
    have h2 : ∫ x, (g x - g0 x) * F0 x ∂μ = ∫ x, g x * F0 x ∂μ - ∫ x, g0 x * F0 x ∂μ := by
      rw [← integral_sub hgF0 hg0F0]; congr 1; ext x; ring
    rw [h1, h2]; ring
  have hint : Integrable (fun x => |F x - F0 x|) μ := (hF.sub hF0).abs
  have e2 : |∫ x, g x * (F x - F0 x) ∂μ| ≤ C * ∫ x, |F x - F0 x| ∂μ := by
    calc |∫ x, g x * (F x - F0 x) ∂μ| ≤ ∫ x, ‖g x * (F x - F0 x)‖ ∂μ := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x => g x * (F x - F0 x))
      _ ≤ ∫ x, C * |F x - F0 x| ∂μ := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
            (hint.const_mul C)
          filter_upwards [hg] with x hx
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ = C * ∫ x, |F x - F0 x| ∂μ := integral_const_mul C _
  rw [e1]
  linarith [abs_add_le (∫ x, g x * (F x - F0 x) ∂μ) (∫ x, (g x - g0 x) * F0 x ∂μ)]

-- (Internal helper, not a book item.)
lemma aux_r1_dct_within {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set ℝ} {b₀ C : ℝ}
    {g : ℝ → X → ℝ} {F0 : X → ℝ} (hF0 : Integrable F0 μ)
    (hmeas : ∀ᶠ b in 𝓝[A] b₀, AEStronglyMeasurable (fun x => (g b x - g b₀ x) * F0 x) μ)
    (hbd : ∀ᶠ b in 𝓝[A] b₀, ∀ᵐ x ∂μ, |g b x - g b₀ x| ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun b => g b x) (𝓝[A] b₀) (𝓝 (g b₀ x))) :
    Tendsto (fun b => ∫ x, (g b x - g b₀ x) * F0 x ∂μ) (𝓝[A] b₀) (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[A] b₀)
    (F := fun b x => (g b x - g b₀ x) * F0 x) (f := fun _ => 0) (fun x => C * |F0 x|) hmeas
    (by filter_upwards [hbd] with b hb
        filter_upwards [hb] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    (hF0.abs.const_mul C)
    (by filter_upwards [hlim] with x hx
        have : Tendsto (fun b => (g b x - g b₀ x) * F0 x) (𝓝[A] b₀)
            (𝓝 ((g b₀ x - g b₀ x) * F0 x)) :=
          (hx.sub tendsto_const_nhds).mul tendsto_const_nhds
        simpa using this)
  simpa using this

-- (Internal helper, not a book item.)
lemma aux_r1_moving_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set ℝ}
    {b₀ C : ℝ} {g F : ℝ → X → ℝ}
    (hFi : ∀ᶠ b in 𝓝[A] b₀, Integrable (F b) μ) (hF0 : Integrable (F b₀) μ)
    (hFnn : ∀ᶠ b in 𝓝[A] b₀, ∀ᵐ x ∂μ, 0 ≤ F b x)
    (hFmass : ∀ᶠ b in 𝓝[A] b₀, ∫ x, F b x ∂μ = ∫ x, F b₀ x ∂μ)
    (hFlim : ∀ᵐ x ∂μ, Tendsto (fun b => F b x) (𝓝[A] b₀) (𝓝 (F b₀ x)))
    (hgF : ∀ᶠ b in 𝓝[A] b₀, Integrable (fun x => g b x * F b x) μ)
    (hgF0 : ∀ᶠ b in 𝓝[A] b₀, Integrable (fun x => g b x * F b₀ x) μ)
    (hg0F0 : Integrable (fun x => g b₀ x * F b₀ x) μ)
    (hgb : ∀ᶠ b in 𝓝[A] b₀, ∀ᵐ x ∂μ, |g b x| ≤ C) (hg0b : ∀ᵐ x ∂μ, |g b₀ x| ≤ C)
    (hmeas : ∀ᶠ b in 𝓝[A] b₀, AEStronglyMeasurable (fun x => (g b x - g b₀ x) * F b₀ x) μ)
    (hglim : ∀ᵐ x ∂μ, Tendsto (fun b => g b x) (𝓝[A] b₀) (𝓝 (g b₀ x))) :
    Tendsto (fun b => ∫ x, g b x * F b x ∂μ) (𝓝[A] b₀) (𝓝 (∫ x, g b₀ x * F b₀ x ∂μ)) := by
  have hS := aux_gen_scheffe hFi hF0 hFnn hFmass hFlim
  have hD := aux_r1_dct_within (C := 2 * C) hF0 hmeas
    (by filter_upwards [hgb] with b hb
        filter_upwards [hb, hg0b] with x h1 h2
        calc |g b x - g b₀ x| ≤ |g b x| + |g b₀ x| := abs_sub _ _
          _ ≤ 2 * C := by linarith) hglim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hup : Tendsto (fun b => C * ∫ x, |F b x - F b₀ x| ∂μ +
      |∫ x, (g b x - g b₀ x) * F b₀ x ∂μ|) (𝓝[A] b₀) (𝓝 0) := by
    have := (hS.const_mul C).add hD.abs
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hup
  filter_upwards [hFi, hgF, hgF0, hgb] with b h1 h2 h3 h4
  rw [Real.norm_eq_abs]
  exact aux_r1_split_bound h2 h3 hg0F0 h1 hF0 h4

-- (Internal helper, not a book item.)
lemma aux_r1_exists_argmax {A : Set ℝ} {a ρ : ℝ} {W : ℝ → ℝ} (hρ : 0 ≤ ρ)
    (hsub : Icc (a - ρ) (a + ρ) ⊆ A)
    (husc : ∀ b ∈ Icc (a - ρ) (a + ρ), UpperSemicontinuousWithinAt W A b)
    (hfar : ∀ b ∈ A, ρ < |b - a| → W b < W a) :
    ∃ a' ∈ Icc (a - ρ) (a + ρ), Rubinstein.Lecture03.IsArgmax W A a' := by
  have haI : a ∈ Icc (a - ρ) (a + ρ) := ⟨by linarith, by linarith⟩
  obtain ⟨a', ha', hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨a, haI⟩ isCompact_Icc
    (fun b hb => (husc b hb).mono hsub)
  refine ⟨a', ha', hsub ha', fun b hb => ?_⟩
  by_cases hbI : b ∈ Icc (a - ρ) (a + ρ)
  · exact hmax hbI
  · have : ρ < |b - a| := by
      by_contra h; push Not at h
      exact hbI ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
    exact (hfar b hb this).le.trans (hmax haI)

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma agentEU_cont_a : ContinuousWithinAt (M.agentEU (payoffOnly s)) M.A a :=
  (M.aux_r1_hasDerivAt_agentEU H.hinterior H.hquad H.hquadlb).continuousAt.continuousWithinAt

-- (Internal helper, not a book item.)
lemma Hw_bound_on {K₂ : Set ℝ} (hK₂ : IsCompact K₂) (hK₂A : K₂ ⊆ M.A) (n : ℕ) :
    ∃ L, 0 ≤ L ∧ ∀ b ∈ K₂, ∀ w ∈ Icc M.c (M.d + ((n : ℝ) + 1) + 1),
      |deriv (fun w => M.H w b) w| ≤ L := by
  set m : ℝ := |M.c - 1| + |M.d + ((n : ℝ) + 1) + 1| with hm
  obtain ⟨L, hL⟩ := M.aux_r1_deriv_bounded H.hconc H.hH2 hK₂ hK₂A m
  refine ⟨max L 0, le_max_right _ _, fun b hb w hw => (hL w ?_ b hb).trans (le_max_left _ _)⟩
  have h1 := neg_abs_le (M.c - 1)
  have h2 := le_abs_self (M.d + ((n : ℝ) + 1) + 1)
  exact ⟨by linarith [hw.1, abs_nonneg (M.d + ((n : ℝ) + 1) + 1)],
    by linarith [hw.2, abs_nonneg (M.c - 1)]⟩

-- (Internal helper, not a book item.)
lemma delta_cont {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {ρw : ℝ}
    (hsub : Icc (a - 2 * ρw) (a + 2 * ρw) ⊆ M.A) {b₀ : ℝ} (hb₀ : b₀ ∈ Icc (a - ρw) (a + ρw))
    (hρw : 0 < ρw) :
    ContinuousWithinAt (fun b => M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
      M.agentEU (payoffOnly s) b) M.A b₀ := by
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσdef
  set K₂ := Icc (a - 2 * ρw) (a + 2 * ρw) with hK₂
  obtain ⟨L, hL0, hL⟩ := H.Hw_bound_on isCompact_Icc hsub n
  have hb₀K : b₀ ∈ K₂ := ⟨by linarith [hb₀.1], by linarith [hb₀.2]⟩
  have hb₀A : b₀ ∈ M.A := hsub hb₀K
  have hσc := H.pert_inClass hηm hC hn ht
  have hσm := H.pert_aemeasurable hηm hC hn ht
  have hevK : ∀ᶠ b in 𝓝[M.A] b₀, b ∈ K₂ ∧ b ∈ M.A := by
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and self_mem_nhdsWithin
    exact Icc_mem_nhds (by linarith [hb₀.1]) (by linarith [hb₀.2])
  set g : ℝ → ℝ × Y → ℝ := fun b p => M.H (σ p.1 p.2) b - M.H (s p.1) b with hg
  set F : ℝ → ℝ × Y → ℝ := fun b p => M.f p.1 p.2 b with hF
  set Cg : ℝ := L * (((n : ℝ) + 1) * (|t| * C)) with hCg
  have hgbd : ∀ b ∈ K₂, ∀ᵐ p ∂M.ν, |g b p| ≤ Cg := fun b hb =>
    H.pert_diff_bound hC hn ht (hsub hb) hL0 (hL b hb)
  have hgm : ∀ b ∈ M.A, AEStronglyMeasurable (g b) M.ν := fun b hb =>
    ((H.aemeas_H hb hσm).sub (H.aemeas_H hb H.hsm)).aestronglyMeasurable
  have hint : ∀ b ∈ K₂, ∀ b' ∈ M.A, Integrable (fun p => g b p * F b' p) M.ν := by
    intro b hb b' hb'
    have := (H.hdens b' hb').1.bdd_mul (hgm b (hsub hb)) (c := Cg)
      ((hgbd b hb).mono fun p hp => by rwa [Real.norm_eq_abs])
    exact this
  have key := aux_r1_moving_integral (μ := M.ν) (A := M.A) (b₀ := b₀) (C := Cg) (g := g) (F := F)
    (hevK.mono fun b hb => (H.hdens b hb.2).1) (H.hdens b₀ hb₀A).1
    (hevK.mono fun b hb => (H.support hb.2).mono fun p hp => hp.le)
    (hevK.mono fun b hb => by simp only [hF]; rw [(H.hdens b hb.2).2, (H.hdens b₀ hb₀A).2])
    (Eventually.of_forall fun p => ((H.hderiv b₀ hb₀A).2 p.1 p.2).1.continuousWithinAt)
    (hevK.mono fun b hb => hint b hb.1 b hb.2) (hevK.mono fun b hb => hint b hb.1 b₀ hb₀A)
    (hint b₀ hb₀K b₀ hb₀A) (hevK.mono fun b hb => hgbd b hb.1) (hgbd b₀ hb₀K)
    (hevK.mono fun b hb => ((hgm b hb.2).sub (hgm b₀ hb₀A)).mul
      (H.hdens b₀ hb₀A).1.aestronglyMeasurable)
    (Eventually.of_forall fun p => ((H.hH2 _ b₀ hb₀A).1.continuousWithinAt).sub
      ((H.hH2 _ b₀ hb₀A).1.continuousWithinAt))
  refine ContinuousWithinAt.congr (f := fun b => ∫ p, g b p * F b p ∂M.ν) key
    (fun b hb => H.agentEU_sub hσc hb) (H.agentEU_sub hσc hb₀A)

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

-- (Internal helper, not a book item.)
def auxR1RouteE (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ r > 0, ∀ b ∈ M.A, 0 < |b - a| → |b - a| < r →
    UpperSemicontinuousWithinAt (M.agentEU (payoffOnly s)) M.A b

-- (Internal helper, not a book item.)
def auxR1RouteF (M : GeneralSignalModel Y) (a : ℝ) : Prop :=
  ∀ m ρ : ℝ, 0 < ρ → ∃ L, ∀ w ∈ Icc M.c m, ∀ b ∈ M.A, a + ρ ≤ b →
    |deriv (fun w => M.H w b) w| ≤ L

-- (Internal helper, not a book item.)
def auxR1RouteI (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν = 0 → M.principalEU (payoffOnly s) a = 0 →
    ∃ r > 0, ∀ b ∈ M.A, 0 < |b - a| → |b - a| < r →
      Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma far_excluded (hRF : auxR1RouteF M a) {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ t₁ > 0, ∀ t, |t| ≤ t₁ → ∀ b ∈ M.A, ρ ≤ |b - a| →
      M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b <
        M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) a := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨δ₀, hδ₀, hsep⟩ := H.hsep ρ hρ
  set m : ℝ := |M.c - 1| + |M.d + K + 1| with hm
  obtain ⟨L, hL⟩ := hRF m ρ hρ
  set L' := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  set C' : ℝ := K ^ 2 * C * (M.agentEU (payoffOnly s) a - M.H M.c a) with hC'
  set Q : ℝ := |C'| + L' * K * C + C + 1 with hQ
  have hQpos : 0 < Q := by positivity
  refine ⟨min (K⁻¹ ^ 2 / 2 / (C + 1)) (δ₀ / (2 * Q)), by positivity, fun t ht b hb hab => ?_⟩
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := ht.trans (min_le_left _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have ht2 : Q * |t| ≤ δ₀ / 2 := by
    have := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hta := abs_nonneg t
  have hW := H.pert_agentEU_a hηm hC hn ht1
  have hℓ := H.phi_abs_le hC H.haA
  have hlow : M.agentEU (payoffOnly s) a - C * |t| ≤
      M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) a := by
    rw [hW]
    have : -(C * |t|) ≤ t * ∫ p, η p * M.f p.1 p.2 a ∂M.ν := by
      have h1 := neg_abs_le (t * ∫ p, η p * M.f p.1 p.2 a ∂M.ν)
      rw [abs_mul] at h1
      have h2 : |t| * |∫ p, η p * M.f p.1 p.2 a ∂M.ν| ≤ |t| * C :=
        mul_le_mul_of_nonneg_left hℓ hta
      linarith
    linarith
  have hsb := hsep b hb hab
  rcases lt_or_ge b a with hba | hba
  · have := H.far_below hηm hC0 hC hn ht1 hb hba
    have h1 : C' * |t| ≤ |C'| * |t| := mul_le_mul_of_nonneg_right (le_abs_self _) hta
    have hLKC : 0 ≤ L' * K * C := by positivity
    have h2 : (|C'| + C) * |t| ≤ Q * |t| := mul_le_mul_of_nonneg_right (by linarith) hta
    have e : ((n : ℝ) + 1) ^ 2 * C * |t| * (M.agentEU (payoffOnly s) a - M.H M.c a) =
        C' * |t| := by rw [hC']; ring
    rw [e] at this
    nlinarith
  · have hab' : a + ρ ≤ b := by
      rw [abs_of_nonneg (by linarith)] at hab; linarith
    have hLb : ∀ w ∈ Icc M.c (M.d + ((n : ℝ) + 1) + 1),
        |deriv (fun w => M.H w b) w| ≤ L' := by
      intro w hw
      refine (hL w ⟨hw.1, ?_⟩ b hb hab').trans (le_max_left _ _)
      have := le_abs_self (M.d + K + 1)
      linarith [hw.2, abs_nonneg (M.c - 1)]
    have := H.delta_abs_le hηm hC hn ht1 hb hL'0 hLb
    have h3 := (le_abs_self _).trans this
    have h4 : L' * (K * (|t| * C)) + C * |t| ≤ Q * |t| := by
      have : L' * (K * (|t| * C)) = L' * K * C * |t| := by ring
      rw [this]; nlinarith [abs_nonneg C']
    linarith

-- (Internal helper, not a book item.)
lemma window : ∃ ρ₀ > 0, Icc (a - ρ₀) (a + ρ₀) ⊆ M.A := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 H.hAa
  refine ⟨r / 2, by positivity, fun b hb => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hb.1, hb.2]

-- (Internal helper, not a book item.)
lemma best_response (hRE : auxR1RouteE M s a) (hRF : auxR1RouteF M a) {η : ℝ × Y → ℝ} {C : ℝ}
    {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) :
    ∃ ρw > 0, ∀ ρ, 0 < ρ → ρ ≤ ρw → ∃ t₁ > 0, ∀ t, |t| ≤ t₁ →
      ∃ a' ∈ Icc (a - ρ) (a + ρ), Rubinstein.Lecture03.IsArgmax
        (M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t)) M.A a' := by
  obtain ⟨rE, hrE, hE⟩ := hRE
  obtain ⟨ρ₀, hρ₀, hsub₀⟩ := H.window
  refine ⟨min (rE / 2) (ρ₀ / 2), by positivity, fun ρ hρ hρw => ?_⟩
  have hρ1 : ρ ≤ rE / 2 := hρw.trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ₀ / 2 := hρw.trans (min_le_right _ _)
  have hsub2 : Icc (a - 2 * ρ) (a + 2 * ρ) ⊆ M.A := fun b hb =>
    hsub₀ ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hsub1 : Icc (a - ρ) (a + ρ) ⊆ M.A := fun b hb =>
    hsub2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
  obtain ⟨t₁, ht₁, hfar⟩ := H.far_excluded hRF hηm hC0 hC hn hρ
  set K : ℝ := (n : ℝ) + 1 with hK
  refine ⟨min t₁ (K⁻¹ ^ 2 / 2 / (C + 1)), by positivity, fun t ht => ?_⟩
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := ht.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  refine aux_r1_exists_argmax hρ.le hsub1 (fun b hb => ?_)
    (fun b hb hab => hfar t (ht.trans (min_le_left _ _)) b hb hab.le)
  have hΔ := H.delta_cont hηm hC hn ht1 hsub2 hb hρ
  have hW : UpperSemicontinuousWithinAt (M.agentEU (payoffOnly s)) M.A b := by
    by_cases hba : b = a
    · rw [hba]; exact H.agentEU_cont_a.upperSemicontinuousWithinAt
    · refine hE b (hsub1 hb) (abs_pos.2 (sub_ne_zero.2 hba)) ?_
      have : |b - a| ≤ ρ := abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
      linarith
  have := hW.add hΔ.upperSemicontinuousWithinAt
  simpa using this

-- (Internal helper, not a book item.)
lemma integrable_near (hRI : auxR1RouteI M s a) :
    ∃ r > 0, ∀ b ∈ M.A, |b - a| < r →
      Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν := by
  have hP := H.hreg.2.2.2.2.2.2
  have ha := H.hsb.1.2.1
  have key : ∀ (q : ℝ → Prop), (∀ᶠ b in 𝓝[M.A \ {a}] a, q b) →
      (∀ b ∈ M.A, b ≠ a → q b → Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν) →
      ∃ r > 0, ∀ b ∈ M.A, |b - a| < r →
        Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν := by
    intro q hq himp
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hq)
    refine ⟨r, hr, fun b hb hab => ?_⟩
    by_cases hba : b = a
    · rw [hba]; exact ha
    · exact himp b hb hba (hball (by rw [Real.dist_eq]; exact hab) ⟨hb, hba⟩)
  by_cases hR : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν = 0
  · by_cases hP0 : M.principalEU (payoffOnly s) a = 0
    · obtain ⟨r, hr, hI⟩ := hRI hR hP0
      refine ⟨r, hr, fun b hb hab => ?_⟩
      by_cases hba : b = a
      · rw [hba]; exact ha
      · exact hI b hb (abs_pos.2 (sub_ne_zero.2 hba)) hab
    · have hcont := hP.continuousWithinAt
      have hev : ∀ᶠ b in 𝓝[M.A] a, M.principalEU (payoffOnly s) b ≠ 0 :=
        hcont (isOpen_ne.mem_nhds hP0)
      refine key (fun b => M.principalEU (payoffOnly s) b ≠ 0)
        (Filter.Eventually.filter_mono (nhdsWithin_mono _ sdiff_subset) hev) ?_
      intro b _ _ hb0
      by_contra hni
      exact hb0 (integral_undef hni)
  · refine key (fun b => M.principalEU (payoffOnly s) b ≠ 0) (hP.eventually_ne hR) ?_
    intro b _ _ hb0
    by_contra hni
    exact hb0 (integral_undef hni)

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979
