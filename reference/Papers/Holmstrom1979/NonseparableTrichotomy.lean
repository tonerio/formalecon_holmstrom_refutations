/-
Holmström (1979), "Moral Hazard and Observability": *Remarks:* (1), printed p. 86. Full reference:
`papers/README.md`.
-/
import Papers.Holmstrom1979.NonseparablePerturbation

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_r1_trichotomy {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : ℕ → Set α}
    (hE : Monotone E) (hEm : ∀ n, NullMeasurableSet (E n) μ) (hcov : ∀ᵐ p ∂μ, ∃ n, p ∈ E n)
    {w₁ w₂ w₃ : α → ℝ} (hw₁ : ∀ n, IntegrableOn w₁ (E n) μ) (hw₂ : ∀ n, IntegrableOn w₂ (E n) μ)
    (hw₃ : ∀ n, IntegrableOn w₃ (E n) μ) (hw₁0 : ¬ (w₁ =ᵐ[μ] 0))
    (hno : ∀ c₁ c₃ : ℝ, ¬ (w₂ =ᵐ[μ] fun p => c₁ * w₁ p + c₃ * w₃ p)) :
    (∃ η ∈ auxGenTest μ E hE, 0 < ∫ p, η p * w₁ p ∂μ ∧ ∫ p, η p * w₂ p ∂μ = 0 ∧
      ∫ p, η p * w₃ p ∂μ < 0) ∨
    ((∃ c : ℝ, w₃ =ᵐ[μ] fun p => c * w₁ p) ∧
      ∃ η ∈ auxGenTest μ E hE, ∫ p, η p * w₁ p ∂μ = 0 ∧ ∫ p, η p * w₂ p ∂μ = 1) := by
  classical
  set T := auxGenTest μ E hE with hTdef
  set ℓ₁ := auxGenEll hE w₁ hw₁ with hℓ₁
  set ℓ₂ := auxGenEll hE w₂ hw₂ with hℓ₂
  set ℓ₃ := auxGenEll hE w₃ hw₃ with hℓ₃
  have hK7 : ∀ w : α → ℝ, (∀ n, IntegrableOn w (E n) μ) →
      (∀ η ∈ T, ∫ p, η p * w p ∂μ = 0) → w =ᵐ[μ] 0 :=
    fun w hw h0 => aux_gen_ae_eq_zero_of_ell hEm hcov hw h0
  have hint : ∀ {w : α → ℝ}, (∀ n, IntegrableOn w (E n) μ) → ∀ η ∈ T,
      Integrable (fun p => η p * w p) μ := fun hw η hη => aux_gen_integrable_mul_of_mem hw hη
  -- `w = c₁ w₁ + c₃ w₃` against every test function forces it a.e.
  have hcomb : ∀ (w u v : α → ℝ) (hw : ∀ n, IntegrableOn w (E n) μ)
      (hu : ∀ n, IntegrableOn u (E n) μ) (hv : ∀ n, IntegrableOn v (E n) μ) (c d : ℝ),
      (∀ η ∈ T, ∫ p, η p * w p ∂μ = c * ∫ p, η p * u p ∂μ + d * ∫ p, η p * v p ∂μ) →
      w =ᵐ[μ] fun p => c * u p + d * v p := by
    intro w u v hw hu hv c d h
    have h0 := hK7 (fun p => w p - (c * u p + d * v p))
      (fun n => (hw n).sub (((hu n).const_mul c).add ((hv n).const_mul d))) (fun η hη => by
        have e : (fun p => η p * (w p - (c * u p + d * v p))) =
            fun p => η p * w p - (c * (η p * u p) + d * (η p * v p)) := by funext p; ring
        have i1 : Integrable (fun p => c * (η p * u p)) μ := (hint hu η hη).const_mul c
        have i2 : Integrable (fun p => d * (η p * v p)) μ := (hint hv η hη).const_mul d
        have i12 : Integrable (fun p => c * (η p * u p) + d * (η p * v p)) μ := i1.add i2
        rw [e, integral_sub (hint hw η hη) i12, integral_add i1 i2, integral_const_mul,
          integral_const_mul, h η hη, sub_self])
    filter_upwards [h0] with p hp
    simp only [Pi.zero_apply] at hp; linarith
  have hη₁ : ∃ η : T, ℓ₁ η = 0 ∧ ℓ₂ η = 1 := by
    have hnot : ¬ LinearMap.ker ℓ₁ ≤ LinearMap.ker ℓ₂ := by
      intro hle
      obtain ⟨c, hc⟩ := aux_gen_ker_le ℓ₂ ℓ₁ hle
      apply hno c 0
      have := hcomb w₂ w₁ w₁ hw₂ hw₁ hw₁ c 0 (fun η hη => by
        have h := congrArg (fun L => L ⟨η, hη⟩) hc
        simp only [LinearMap.smul_apply, smul_eq_mul] at h
        change ∫ p, η p * w₂ p ∂μ = c * ∫ p, η p * w₁ p ∂μ at h
        rw [h]; ring)
      filter_upwards [this] with p hp; rw [hp]; ring
    obtain ⟨η, hη1, hη2⟩ := SetLike.not_le_iff_exists.mp hnot
    rw [LinearMap.mem_ker] at hη1 hη2
    exact ⟨(ℓ₂ η)⁻¹ • η, by simp [hη1], by simp [hη2]⟩
  have hζ : ∃ ζ : T, ℓ₁ ζ = 1 ∧ ℓ₂ ζ = 0 := by
    have hnot : ¬ LinearMap.ker ℓ₂ ≤ LinearMap.ker ℓ₁ := by
      intro hle
      obtain ⟨c, hc⟩ := aux_gen_ker_le ℓ₁ ℓ₂ hle
      have hw := hcomb w₁ w₂ w₂ hw₁ hw₂ hw₂ c 0 (fun η hη => by
        have h := congrArg (fun L => L ⟨η, hη⟩) hc
        simp only [LinearMap.smul_apply, smul_eq_mul] at h
        change ∫ p, η p * w₁ p ∂μ = c * ∫ p, η p * w₂ p ∂μ at h
        rw [h]; ring)
      by_cases hc0 : c = 0
      · apply hw₁0
        filter_upwards [hw] with p hp
        rw [hp, hc0]; simp
      · apply hno c⁻¹ 0
        filter_upwards [hw] with p hp
        rw [hp]; field_simp; ring
    obtain ⟨ζ, hζ2, hζ1⟩ := SetLike.not_le_iff_exists.mp hnot
    rw [LinearMap.mem_ker] at hζ1 hζ2
    exact ⟨(ℓ₁ ζ)⁻¹ • ζ, by simp [hζ1], by simp [hζ2]⟩
  by_cases hspan : LinearMap.ker ℓ₁ ⊓ LinearMap.ker ℓ₂ ≤ LinearMap.ker ℓ₃
  · obtain ⟨c₁, c₂, hαβ⟩ := aux_gen_span_two ℓ₁ ℓ₂ ℓ₃ hspan
    have hw := hcomb w₃ w₁ w₂ hw₃ hw₁ hw₂ c₁ c₂ (fun η hη => by
      have h := congrArg (fun L => L ⟨η, hη⟩) hαβ
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
      change c₁ * ∫ p, η p * w₁ p ∂μ + c₂ * ∫ p, η p * w₂ p ∂μ = ∫ p, η p * w₃ p ∂μ at h
      rw [h])
    by_cases hc₂ : c₂ = 0
    · right
      refine ⟨⟨c₁, ?_⟩, ?_⟩
      · filter_upwards [hw] with p hp; rw [hp, hc₂]; ring
      · obtain ⟨η, hη1, hη2⟩ := hη₁
        exact ⟨η, η.2, hη1, hη2⟩
    · exfalso
      apply hno (-c₁ / c₂) c₂⁻¹
      filter_upwards [hw] with p hp
      rw [hp]; field_simp; ring
  · left
    obtain ⟨v, hv1, hv2, hv3⟩ := aux_gen_witness ℓ₁ ℓ₂ ℓ₃ hspan
    obtain ⟨ζ, hζ1, hζ2⟩ := hζ
    set δ : ℝ := 1 / (2 * (|ℓ₃ ζ| + 1)) with hδ
    have hδpos : 0 < δ := by positivity
    have hδ3 : δ * ℓ₃ ζ ≤ 1 / 2 := by
      have h0 : δ * ℓ₃ ζ ≤ δ * |ℓ₃ ζ| := mul_le_mul_of_nonneg_left (le_abs_self _) hδpos.le
      have h1 : δ * |ℓ₃ ζ| ≤ 1 / 2 := by
        rw [hδ, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
      linarith
    set η' : T := v + δ • ζ with hη'
    have e1 : ℓ₁ η' = δ := by rw [hη', map_add, map_smul, hv1, hζ1]; simp
    have e2 : ℓ₂ η' = 0 := by rw [hη', map_add, map_smul, hv2, hζ2]; simp
    have e3 : ℓ₃ η' = -1 + δ * ℓ₃ ζ := by rw [hη', map_add, map_smul, hv3]; simp
    refine ⟨η', η'.2, ?_, e2, ?_⟩
    · change ℓ₁ η' > 0; rw [e1]; exact hδpos
    · change ℓ₃ η' < 0; rw [e3]; linarith

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma no16 : ¬ M.Eq16At a :=
  M.aux_r1_not_eq16At H.hdens H.hderiv H.h21 H.hGconc H.hconc H.hA H.hzf H.hinf H.haA

-- (Internal helper, not a book item.)
lemma trichotomy :
    (∃ (η : ℝ × Y → ℝ) (C : ℝ) (n : ℕ), AEStronglyMeasurable η M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ (∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) ∧
      0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν ∧
      ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 0 ∧
      ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a ∂M.ν < 0) ∨
    ((∃ α : ℝ, ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α) ∧
      ∃ (η : ℝ × Y → ℝ) (C : ℝ) (n : ℕ), AEStronglyMeasurable η M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ (∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) ∧
      ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0 ∧
      ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 1) := by
  classical
  set E := auxR1Good M s a D with hEdef
  have hE : Monotone E := H.good_mono
  set mrs : ℝ → ℝ := fun x => SignalModel.auxGenMrs (M.auxR1Shadow a) s x with hmrs
  have hw₁ : ∀ n, IntegrableOn (fun p : ℝ × Y => M.f p.1 p.2 a) (E n) M.ν :=
    fun n => (H.hdens a H.haA).1.integrableOn
  have hw₂ : ∀ n, IntegrableOn (fun p : ℝ × Y => M.fa p.1 p.2 a +
      auxR1Kappa M s a p.1 * M.f p.1 p.2 a) (E n) M.ν := by
    intro n
    refine H.hreg.1.integrableOn.add ?_
    refine Integrable.bdd_mul (c := ((n : ℝ) + 1) ^ 2) (H.hdens a H.haA).1.restrict
      H.aemeas_kappa.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hp
    rw [Real.norm_eq_abs]; exact H.good_kappa hp
  have hw₃ : ∀ n, IntegrableOn (fun p : ℝ × Y => mrs p.1 * M.f p.1 p.2 a) (E n) M.ν := by
    intro n
    refine Integrable.bdd_mul (c := (n : ℝ) + 1) (H.hdens a H.haA).1.restrict
      H.aemeas_mrs.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hp
    rw [Real.norm_eq_abs]; exact hp.1.2.2.2.2.1
  have hw₁0 : ¬ ((fun p : ℝ × Y => M.f p.1 p.2 a) =ᵐ[M.ν] 0) := by
    intro h
    have := (H.hdens a H.haA).2
    rw [integral_congr_ae h] at this
    simp at this
  have hno : ∀ c₁ c₃ : ℝ, ¬ ((fun p : ℝ × Y => M.fa p.1 p.2 a +
      auxR1Kappa M s a p.1 * M.f p.1 p.2 a) =ᵐ[M.ν]
        fun p => c₁ * M.f p.1 p.2 a + c₃ * (mrs p.1 * M.f p.1 p.2 a)) := by
    intro c₁ c₃ h
    apply H.no16
    refine ⟨fun x => c₁ + c₃ * mrs x - auxR1Kappa M s a x, ?_⟩
    filter_upwards [h, H.support H.haA] with p hp hfp
    rw [div_eq_iff hfp.ne']
    linarith
  have hunpack : ∀ η ∈ auxGenTest M.ν E hE, ∃ C : ℝ, ∃ n : ℕ, AEStronglyMeasurable η M.ν ∧
      0 ≤ C ∧ (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ ∀ᵐ p ∂M.ν, p ∉ E n → η p = 0 := by
    rintro η ⟨hm, ⟨C, hC⟩, ⟨n, hn⟩⟩
    refine ⟨max C 0, n, hm, le_max_right _ _, ?_, hn⟩
    filter_upwards [hC] with p hp
    rw [← Real.norm_eq_abs]; exact hp.trans (le_max_left _ _)
  rcases aux_r1_trichotomy hE H.good_null H.good_cover hw₁ hw₂ hw₃ hw₁0 hno with
    ⟨η, hηT, h1, h2, h3⟩ | ⟨⟨α, hα⟩, η, hηT, h1, h2⟩
  · left
    obtain ⟨C, n, hm, hC0, hC, hn⟩ := hunpack η hηT
    refine ⟨η, C, n, hm, hC0, hC, hn, h1, h2, ?_⟩
    have e : (fun p : ℝ × Y => SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p *
        M.f p.1 p.2 a) = fun p => η p * (mrs p.1 * M.f p.1 p.2 a) := by funext p; ring
    rw [e]; exact h3
  · right
    refine ⟨⟨α, ?_⟩, ?_⟩
    · filter_upwards [hα, H.support H.haA] with p hp hfp
      have : (mrs p.1 - α) * M.f p.1 p.2 a = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hfp.ne'
    · obtain ⟨C, n, hm, hC0, hC, hn⟩ := hunpack η hηT
      exact ⟨η, C, n, hm, hC0, hC, hn, h1, h2⟩

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979
