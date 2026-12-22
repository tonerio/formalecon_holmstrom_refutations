/-
Holmström (1979), "Moral Hazard and Observability": *Remarks:* (4), printed p. 86. Full reference:
`papers/README.md`.
-/
import Papers.Holmstrom1979.AdditionalSignalPerturbation
import Papers.Holmstrom1979.InformativeSignalDominance
import Papers.Holmstrom1979.Informativeness

open MeasureTheory Set Filter Topology TopologicalSpace

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxR4Setup

variable {M : SignalModel Y} {σ₀ : ℝ → Y → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR4Setup M σ₀ a D)
include H

-- (Internal helper, not a book item.)
lemma dominates_of_caseA_witness (hsep : ∀ ε > 0, ∃ δ > 0, ∀ b ∈ M.A, ε ≤ |b - a| →
      M.agentEU σ₀ b + δ ≤ M.agentEU σ₀ a)
    (hquad : ∃ k > 0, ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
      M.agentEU σ₀ b + k * (b - a) ^ 2 ≤ M.agentEU σ₀ a)
    {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR4Good M σ₀ a D n → η p = 0)
    (h1 : 0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν) (h2 : ∫ p, η p * M.fa p.1 p.2 a ∂M.ν = 0)
    (h3 : ∫ p, auxR4Mrs M σ₀ p * η p * M.f p.1 p.2 a ∂M.ν < 0) :
    ∃ t : ℝ, 0 < t ∧ M.InClass (auxR4Pert M σ₀ η t) ∧
      Integrable (fun p => M.G (p.1 - auxR4Pert M σ₀ η t p.1 p.2) * M.f p.1 p.2 a) M.ν ∧
      Rubinstein.Lecture03.IsArgmax (M.agentEU (auxR4Pert M σ₀ η t)) M.A a ∧
      M.principalEU σ₀ a < M.principalEU (auxR4Pert M σ₀ η t) a ∧
      M.agentEU σ₀ a < M.agentEU (auxR4Pert M σ₀ η t) a := by
  set δ := ∫ p, η p * M.f p.1 p.2 a ∂M.ν with hδ
  set L := ∫ p, auxR4Mrs M σ₀ p * η p * M.f p.1 p.2 a ∂M.ν with hL
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  have hKi : 0 < K⁻¹ := inv_pos.2 hKpos
  obtain ⟨k, hk, rq, hrq, hq⟩ := hquad
  set ε0 := min (K⁻¹ / 2) rq with hε0
  have hε0pos : 0 < ε0 := lt_min (by positivity) hrq
  obtain ⟨δ0, hδ0, hsep0⟩ := hsep ε0 hε0pos
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((∀ b ∈ M.A, Integrable (fun p => M.G (p.1 - σ₀ p.1 p.2) * M.f p.1 p.2 b) M.ν →
        Integrable (fun p => M.G (p.1 - auxR4Pert M σ₀ η t p.1 p.2) * M.f p.1 p.2 b) M.ν ∧
        |M.principalEU (auxR4Pert M σ₀ η t) b - M.principalEU (σ₀) b +
          t * ∫ p, auxR4Mrs M σ₀ p * η p * M.f p.1 p.2 b ∂M.ν| ≤ (-L / 2) * |t|) ∧
        |t| * (C + 1) < K⁻¹ ^ 2 / 2 ∧ t < k / (K * C + 1) ∧ t < δ0 / (C + 1)) ∧ t ∈ Ioi 0 := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hc : Tendsto (fun t : ℝ => |t| * (C + 1)) (𝓝 0) (𝓝 (|0| * (C + 1))) :=
      (continuous_abs.mul continuous_const).tendsto 0
    rw [abs_zero, zero_mul] at hc
    exact (H.pert_principal hηm hC0 hC hn (ε := -L / 2) (by linarith)).and
      ((hc.eventually (eventually_lt_nhds (by positivity))).and
        ((eventually_lt_nhds (by positivity : (0 : ℝ) < k / (K * C + 1))).and
          (eventually_lt_nhds (by positivity : (0 : ℝ) < δ0 / (C + 1)))))
  obtain ⟨t, ⟨hP, hwin, htk, htδ⟩, htpos⟩ := hev.exists
  have ht : 0 < t := htpos
  have hwin' : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := hwin.le
  have htk' : t * (K * C) ≤ k := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < K * C + 1)).1 htk; nlinarith
  have htδ' : t * C ≤ δ0 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < C + 1)).1 htδ; nlinarith
  set σ := auxR4Pert M σ₀ η t with hσ
  have hW : ∀ b ∈ M.A, M.agentEU σ b = M.agentEU (σ₀) b +
      t * ∫ p, η p * M.f p.1 p.2 b ∂M.ν := fun b hb => H.pert_agentEU hηm hC hn hwin' hb
  obtain ⟨hint, hPa⟩ := hP a H.haA H.intG
  refine ⟨t, ht, H.pert_inClass hηm hC hn hwin', hint, ⟨H.haA, fun b hb => ?_⟩, ?_, ?_⟩
  · rw [hW b hb, hW a H.haA]
    by_cases hba : ε0 ≤ |b - a|
    · have h4 := hsep0 b hb hba
      have h5 : t * ∫ p, η p * M.f p.1 p.2 b ∂M.ν ≤ t * C :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (H.phi_abs_le hC hb)) ht.le
      have h6 : 0 ≤ t * δ := (mul_pos ht h1).le
      linarith
    · push Not at hba
      have hb1 : |b - a| < K⁻¹ := lt_of_lt_of_le hba ((min_le_left _ _).trans (by linarith))
      have hb2 : |b - a| ≤ rq := hba.le.trans (min_le_right _ _)
      have hqb := hq b hb hb2
      have hT := H.phi_taylor hηm hC0 hC hn hb hb1
      rw [h2, zero_mul, sub_zero] at hT
      have hT' : ∫ p, η p * M.f p.1 p.2 b ∂M.ν ≤ δ + K * C * (b - a) ^ 2 := by
        have := le_abs_self ((∫ p, η p * M.f p.1 p.2 b ∂M.ν) - δ); linarith
      have h7 : t * ∫ p, η p * M.f p.1 p.2 b ∂M.ν ≤ t * δ + t * (K * C) * (b - a) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hT' ht.le; nlinarith
      have h8 : t * (K * C) * (b - a) ^ 2 ≤ k * (b - a) ^ 2 :=
        mul_le_mul_of_nonneg_right htk' (sq_nonneg _)
      linarith
  · rw [abs_of_pos ht] at hPa
    have := neg_abs_le (M.principalEU σ a - M.principalEU (σ₀) a + t * L)
    have hL0 : 0 < -L * t / 2 := by have := mul_pos (neg_pos.2 h3) ht; linarith
    nlinarith
  · rw [hW a H.haA]
    have := mul_pos ht h1
    linarith

-- (Internal helper, not a book item.)
lemma dominates_of_caseA (hsep : ∀ ε > 0, ∃ δ > 0, ∀ b ∈ M.A, ε ≤ |b - a| →
      M.agentEU σ₀ b + δ ≤ M.agentEU σ₀ a)
    (hquad : ∃ k > 0, ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
      M.agentEU σ₀ b + k * (b - a) ^ 2 ≤ M.agentEU σ₀ a)
    {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR4Good M σ₀ a D n → η p = 0)
    (h1 : 0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν) (h2 : ∫ p, η p * M.fa p.1 p.2 a ∂M.ν = 0)
    (h3 : ∫ p, auxR4Mrs M σ₀ p * η p * M.f p.1 p.2 a ∂M.ν < 0) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.InClass σ ∧
      Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') M.ν ∧
      Rubinstein.Lecture03.IsArgmax (M.agentEU σ) M.A a' ∧
      M.principalEU σ₀ a < M.principalEU σ a' ∧ M.agentEU σ₀ a < M.agentEU σ a' := by
  obtain ⟨t, -, h⟩ := H.dominates_of_caseA_witness hsep hquad hηm hC0 hC hn h1 h2 h3
  exact ⟨_, a, h⟩

-- (Internal helper, not a book item.)
lemma integrableOn_f (n : ℕ) : IntegrableOn (fun p => M.f p.1 p.2 a) (auxR4Good M σ₀ a D n) M.ν :=
  (H.std.density a H.haA).1.integrableOn

-- (Internal helper, not a book item.)
lemma integrableOn_fa (n : ℕ) :
    IntegrableOn (fun p => M.fa p.1 p.2 a) (auxR4Good M σ₀ a D n) M.ν :=
  H.faInt.integrableOn

-- (Internal helper, not a book item.)
lemma integrableOn_mf (n : ℕ) :
    IntegrableOn (fun p => auxR4Mrs M σ₀ p * M.f p.1 p.2 a) (auxR4Good M σ₀ a D n) M.ν := by
  refine Integrable.bdd_mul (c := (n : ℝ) + 1) (H.std.density a H.haA).1.restrict
    H.aemeas_mrs.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hp
  rw [Real.norm_eq_abs]; exact hp.2.2.2.2.1

-- (Internal helper, not a book item.)
lemma trichotomy (hR : ∀ α β : ℝ, ¬ ∀ᵐ p ∂M.ν,
      M.fa p.1 p.2 a = (α + β * auxR4Mrs M σ₀ p) * M.f p.1 p.2 a) :
    (∃ (η : ℝ × Y → ℝ) (C : ℝ) (n : ℕ), AEStronglyMeasurable η M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ (∀ᵐ p ∂M.ν, p ∉ auxR4Good M σ₀ a D n → η p = 0) ∧
      0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν ∧ ∫ p, η p * M.fa p.1 p.2 a ∂M.ν = 0 ∧
      ∫ p, auxR4Mrs M σ₀ p * η p * M.f p.1 p.2 a ∂M.ν < 0) ∨
    (∃ α : ℝ, ∀ᵐ p ∂M.ν, auxR4Mrs M σ₀ p = α) := by
  classical
  set E := auxR4Good M σ₀ a D with hEdef
  have hE : Monotone E := H.good_mono
  set T := auxGenTest M.ν E hE with hTdef
  set ℓ₁ := auxGenEll hE (fun p => M.f p.1 p.2 a) H.integrableOn_f with hℓ₁
  set ℓ₂ := auxGenEll hE (fun p => M.fa p.1 p.2 a) H.integrableOn_fa with hℓ₂
  set ℓ₃ := auxGenEll hE (fun p => auxR4Mrs M σ₀ p * M.f p.1 p.2 a) H.integrableOn_mf
    with hℓ₃
  have hEm : ∀ n, NullMeasurableSet (E n) M.ν := H.good_null
  have hcov : ∀ᵐ p ∂M.ν, ∃ n, p ∈ E n := H.good_cover
  have hfpos := H.std.support a H.haA
  have hK7 : ∀ w : ℝ × Y → ℝ, (∀ n, IntegrableOn w (E n) M.ν) →
      (∀ η ∈ T, ∫ p, η p * w p ∂M.ν = 0) → w =ᵐ[M.ν] 0 :=
    fun w hw h0 => aux_gen_ae_eq_zero_of_ell hEm hcov hw h0
  have hint : ∀ {w : ℝ × Y → ℝ}, (∀ n, IntegrableOn w (E n) M.ν) → ∀ η ∈ T,
      Integrable (fun p => η p * w p) M.ν := fun hw η hη =>
    aux_gen_integrable_mul_of_mem hw hη
  have hη₁ : ∃ η : T, ℓ₁ η = 0 ∧ ℓ₂ η = 1 := by
    have hnot : ¬ LinearMap.ker ℓ₁ ≤ LinearMap.ker ℓ₂ := by
      intro hle
      obtain ⟨c, hc⟩ := aux_gen_ker_le ℓ₂ ℓ₁ hle
      have hw := hK7 (fun p => M.fa p.1 p.2 a - c * M.f p.1 p.2 a)
        (fun n => (H.integrableOn_fa n).sub ((H.integrableOn_f n).const_mul c)) (fun η hη => by
          have h := congrArg (fun L => L ⟨η, hη⟩) hc
          simp only [LinearMap.smul_apply, smul_eq_mul] at h
          change ∫ p, η p * M.fa p.1 p.2 a ∂M.ν = c * ∫ p, η p * M.f p.1 p.2 a ∂M.ν at h
          have e : (fun p => η p * (M.fa p.1 p.2 a - c * M.f p.1 p.2 a)) =
              fun p => η p * M.fa p.1 p.2 a - c * (η p * M.f p.1 p.2 a) := by
            funext p; ring
          rw [e, integral_sub (hint H.integrableOn_fa η hη)
            ((hint H.integrableOn_f η hη).const_mul c), integral_const_mul, h, sub_self])
      exact hR c 0 (by
        filter_upwards [hw] with p hp
        simp only [Pi.zero_apply] at hp; linarith)
    obtain ⟨η, hη1, hη2⟩ := SetLike.not_le_iff_exists.mp hnot
    rw [LinearMap.mem_ker] at hη1 hη2
    exact ⟨(ℓ₂ η)⁻¹ • η, by simp [hη1], by simp [hη2]⟩
  have hζ : ∃ ζ : T, ℓ₁ ζ = 1 ∧ ℓ₂ ζ = 0 := by
    have hnot : ¬ LinearMap.ker ℓ₂ ≤ LinearMap.ker ℓ₁ := by
      intro hle
      obtain ⟨c, hc⟩ := aux_gen_ker_le ℓ₁ ℓ₂ hle
      have hw := hK7 (fun p => M.f p.1 p.2 a - c * M.fa p.1 p.2 a)
        (fun n => (H.integrableOn_f n).sub ((H.integrableOn_fa n).const_mul c)) (fun η hη => by
          have h := congrArg (fun L => L ⟨η, hη⟩) hc
          simp only [LinearMap.smul_apply, smul_eq_mul] at h
          change ∫ p, η p * M.f p.1 p.2 a ∂M.ν = c * ∫ p, η p * M.fa p.1 p.2 a ∂M.ν at h
          have e : (fun p => η p * (M.f p.1 p.2 a - c * M.fa p.1 p.2 a)) =
              fun p => η p * M.f p.1 p.2 a - c * (η p * M.fa p.1 p.2 a) := by
            funext p; ring
          rw [e, integral_sub (hint H.integrableOn_f η hη)
            ((hint H.integrableOn_fa η hη).const_mul c), integral_const_mul, h, sub_self])
      by_cases hc0 : c = 0
      · have h0 : (fun p => M.f p.1 p.2 a) =ᵐ[M.ν] 0 := by
          filter_upwards [hw] with p hp
          simp only [Pi.zero_apply, hc0, zero_mul, sub_zero] at hp ⊢; exact hp
        have := (H.std.density a H.haA).2
        rw [integral_congr_ae h0] at this
        simp at this
      · exact hR c⁻¹ 0 (by
          filter_upwards [hw] with p hp
          simp only [Pi.zero_apply] at hp
          field_simp
          linarith)
    obtain ⟨ζ, hζ2, hζ1⟩ := SetLike.not_le_iff_exists.mp hnot
    rw [LinearMap.mem_ker] at hζ1 hζ2
    exact ⟨(ℓ₁ ζ)⁻¹ • ζ, by simp [hζ1], by simp [hζ2]⟩
  have hunpack : ∀ η : T, ∃ C : ℝ, ∃ n : ℕ, AEStronglyMeasurable (η : ℝ × Y → ℝ) M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |(η : ℝ × Y → ℝ) p| ≤ C) ∧
      ∀ᵐ p ∂M.ν, p ∉ E n → (η : ℝ × Y → ℝ) p = 0 := by
    rintro ⟨η, hm, ⟨C, hC⟩, ⟨n, hn⟩⟩
    refine ⟨max C 0, n, hm, le_max_right _ _, ?_, hn⟩
    filter_upwards [hC] with p hp
    rw [← Real.norm_eq_abs]; exact hp.trans (le_max_left _ _)
  by_cases hspan : LinearMap.ker ℓ₁ ⊓ LinearMap.ker ℓ₂ ≤ LinearMap.ker ℓ₃
  · obtain ⟨α, β, hαβ⟩ := aux_gen_span_two ℓ₁ ℓ₂ ℓ₃ hspan
    have hw := hK7 (fun p => auxR4Mrs M σ₀ p * M.f p.1 p.2 a - α * M.f p.1 p.2 a -
        β * M.fa p.1 p.2 a)
      (fun n => ((H.integrableOn_mf n).sub ((H.integrableOn_f n).const_mul α)).sub
        ((H.integrableOn_fa n).const_mul β)) (fun η hη => by
        have h := congrArg (fun L => L ⟨η, hη⟩) hαβ
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
        change α * ∫ p, η p * M.f p.1 p.2 a ∂M.ν + β * ∫ p, η p * M.fa p.1 p.2 a ∂M.ν =
          ∫ p, η p * (auxR4Mrs M σ₀ p * M.f p.1 p.2 a) ∂M.ν at h
        have e : (fun p => η p * (auxR4Mrs M σ₀ p * M.f p.1 p.2 a - α * M.f p.1 p.2 a -
            β * M.fa p.1 p.2 a)) = fun p => η p * (auxR4Mrs M σ₀ p * M.f p.1 p.2 a) -
              α * (η p * M.f p.1 p.2 a) - β * (η p * M.fa p.1 p.2 a) := by
          funext p; ring
        have i1 := hint H.integrableOn_mf η hη
        have i2 := (hint H.integrableOn_f η hη).const_mul α
        have i3 := (hint H.integrableOn_fa η hη).const_mul β
        have i12 : Integrable (fun p => η p * (auxR4Mrs M σ₀ p * M.f p.1 p.2 a) -
            α * (η p * M.f p.1 p.2 a)) M.ν := i1.sub i2
        rw [e, integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
          ← h]
        ring)
    by_cases hβ : β = 0
    · right
      refine ⟨α, ?_⟩
      filter_upwards [hw, hfpos] with p hp hfp
      simp only [Pi.zero_apply, hβ, zero_mul, sub_zero] at hp
      have : (auxR4Mrs M σ₀ p - α) * M.f p.1 p.2 a = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hfp.ne'
    · exfalso
      exact hR (-α / β) (1 / β) (by
        filter_upwards [hw] with p hp
        simp only [Pi.zero_apply] at hp
        field_simp
        linarith)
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
    obtain ⟨C, n, hm, hC0, hC, hn⟩ := hunpack η'
    refine ⟨η', C, n, hm, hC0, hC, hn, ?_, e2, ?_⟩
    · change ℓ₁ η' > 0; rw [e1]; exact hδpos
    · have : ∫ p, auxR4Mrs M σ₀ p * (η' : ℝ × Y → ℝ) p * M.f p.1 p.2 a ∂M.ν = ℓ₃ η' := by
        change _ = ∫ p, (η' : ℝ × Y → ℝ) p * (auxR4Mrs M σ₀ p * M.f p.1 p.2 a) ∂M.ν
        congr 1; funext p; ring
      rw [this, e3]; linarith

end AuxR4Setup

end SignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y₁ Y₂ : Type*} [MeasurableSpace (Y₁ × Y₂)] {M : SignalModel (Y₁ × Y₂)}

-- (Internal helper, not a book item.)
lemma aux_r4_standing
    (hriskAverse : Differentiable ℝ M.U ∧ Differentiable ℝ (deriv M.U) ∧
      ∀ w, deriv (deriv M.U) w < 0)
    (hprincipalConcave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
      ∀ w, deriv (deriv M.G) w ≤ 0)
    (hdensity : ∀ b ∈ M.A, Integrable (fun p => M.f p.1 p.2 b) M.ν ∧ ∫ p, M.f p.1 p.2 b ∂M.ν = 1)
    (hderivs : ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ ∀ x y,
      HasDerivWithinAt (fun b' => M.f x y b') (M.fa x y b) M.A b ∧
      HasDerivWithinAt (fun b' => M.fa x y b') (M.faa x y b) M.A b)
    (hzf : M.ZeroFreeAlongActions) : M.Standing :=
  ⟨hriskAverse, hprincipalConcave, hdensity, fun b hb => hzf.mono fun _ hp => hp b hb, hderivs⟩

-- (Internal helper, not a book item.)
lemma aux_r4_noninformativeGiven_of_eq16Given (hM : M.Standing) (hA : IsPreconnected M.A)
    (hzf : M.ZeroFreeAlongActions) (h16 : ∀ b ∈ M.A, M.Eq16GivenAt b) :
    IsNoninformativeGiven M.A M.ν M.f := by
  classical
  rcases M.A.eq_empty_or_nonempty with hAe | ⟨b₀, hb₀⟩
  · exact ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun a ha => by simp [hAe] at ha⟩
  obtain ⟨D, hDA, hDc, hAD⟩ := (IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  choose! H hH using h16
  have hDae : ∀ᵐ p ∂M.ν, ∀ b ∈ D, M.fa p.1 p.2 b / M.f p.1 p.2 b = H b p.1 p.2.1 :=
    (ae_ball_iff hDc).mpr (fun b hb => hH b (hDA hb))
  set E : Set (ℝ × (Y₁ × Y₂)) := {p | (∀ b ∈ M.A, 0 < M.f p.1 p.2 b) ∧
    ∀ b ∈ D, M.fa p.1 p.2 b / M.f p.1 p.2 b = H b p.1 p.2.1} with hEdef
  have hE : ∀ᵐ p ∂M.ν, p ∈ E := hzf.and hDae
  refine ⟨fun x y₁ b => if h : ∃ q ∈ E, q.1 = x ∧ q.2.1 = y₁ then
      M.f h.choose.1 h.choose.2 b / M.f h.choose.1 h.choose.2 b₀ else 0,
    fun x y₁ y₂ => M.f x (y₁, y₂) b₀, ?_⟩
  intro b hb
  filter_upwards [hE] with p hp
  have hex : ∃ q ∈ E, q.1 = p.1 ∧ q.2.1 = p.2.1 := ⟨p, hp, rfl, rfl⟩
  simp only [dif_pos hex]
  obtain ⟨hqE, hq1, hq2⟩ := hex.choose_spec
  set q := hex.choose with hqdef
  have hscore : ∀ d ∈ D, M.fa p.1 p.2 d / M.f p.1 p.2 d = M.fa q.1 q.2 d / M.f q.1 q.2 d := by
    intro d hd
    rw [hp.2 d hd, hqE.2 d hd, hq1, hq2]
  have key := aux_gen_ratio_const hM hA hDA hAD hp.1 hqE.1 hscore hb₀ hb
  have hqb₀ := hqE.1 b₀ hb₀
  have e : M.f p.1 (p.2.1, p.2.2) b₀ = M.f p.1 p.2 b₀ := rfl
  rw [e]
  field_simp
  linarith [key]

-- (Internal helper, not a book item.)
lemma aux_r4_payoffOnly_of_mrs_const (hM : M.Standing) (hU : M.AgentMarginalUtilityNonneg)
    (hG : M.PrincipalMarginalUtilityPos) {s : ℝ → Y₁ → ℝ} (hband : M.StrictlyInsideBandGiven s)
    (hν : M.ν ≠ 0) {α : ℝ} (hα : ∀ᵐ p ∂M.ν, auxR4Mrs M (payoffAndFirst s) p = α) :
    ∃ sstar : ℝ → ℝ, ∀ᵐ p ∂M.ν, s p.1 p.2.1 = sstar p.1 := by
  classical
  have hpos : ∀ᵐ p ∂M.ν, 0 < deriv M.G (p.1 - s p.1 p.2.1) ∧ 0 < deriv M.U (s p.1 p.2.1) := by
    filter_upwards [hband, hU, hG] with p hb hUp hGp
    exact ⟨hGp _ ⟨hb.1.le, hb.2.le⟩, aux_deriv_U_pos hM hUp ⟨hb.1.le, hb.2⟩⟩
  have hαpos : 0 < α := by
    haveI : (ae M.ν).NeBot := ae_neBot.2 hν
    obtain ⟨p, hp1, hp2⟩ := (hpos.and hα).exists
    rw [← hp2]
    simp only [auxR4Mrs, payoffAndFirst]
    exact div_pos hp1.1 hp1.2
  have hmono : ∀ x, StrictMono (fun w => deriv M.G (x - w) - α * deriv M.U w) := by
    intro x
    have h1 : Monotone (fun w => deriv M.G (x - w)) :=
      (aux_antitone_deriv_G hM).comp (fun u v huv => sub_le_sub_left huv x)
    have h2 : StrictMono (fun w => -(α * deriv M.U w)) :=
      ((aux_strictAnti_deriv_U hM).const_mul hαpos).neg
    have h3 := h1.add_strictMono h2
    simpa [sub_eq_add_neg] using h3
  refine ⟨fun x => if h : ∃ w, deriv M.G (x - w) - α * deriv M.U w = 0 then h.choose else 0, ?_⟩
  filter_upwards [hpos, hα] with p hp hpα
  have hroot : deriv M.G (p.1 - s p.1 p.2.1) - α * deriv M.U (s p.1 p.2.1) = 0 := by
    simp only [auxR4Mrs, payoffAndFirst] at hpα
    rw [div_eq_iff hp.2.ne'] at hpα
    linarith
  have hex : ∃ w, deriv M.G (p.1 - w) - α * deriv M.U w = 0 := ⟨_, hroot⟩
  simp only [dif_pos hex]
  exact (hmono p.1).injective (hroot.trans hex.choose_spec.symm)

-- (Internal helper, not a book item.)
lemma aux_r4_agentEU_payoffOnly {s : ℝ → Y₁ → ℝ} {sstar : ℝ → ℝ}
    (hs : ∀ᵐ p ∂M.ν, s p.1 p.2.1 = sstar p.1) :
    M.agentEU (payoffOnly sstar) = M.agentEU (payoffAndFirst s) := by
  funext b
  unfold agentEU
  refine integral_congr_ae ?_
  filter_upwards [hs] with p hp
  simp only [payoffOnly, payoffAndFirst, hp]

-- (Internal helper, not a book item.)
lemma aux_r4_principalEU_payoffOnly {s : ℝ → Y₁ → ℝ} {sstar : ℝ → ℝ}
    (hs : ∀ᵐ p ∂M.ν, s p.1 p.2.1 = sstar p.1) :
    M.principalEU (payoffOnly sstar) = M.principalEU (payoffAndFirst s) := by
  funext b
  unfold principalEU
  refine integral_congr_ae ?_
  filter_upwards [hs] with p hp
  simp only [payoffOnly, payoffAndFirst, hp]

-- (Internal helper, not a book item.)
lemma aux_r4_dominates_of_mrs_const (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    (hFa : M.FaNonpos) {s : ℝ → Y₁ → ℝ} {a : ℝ} (hsb : M.IsSecondBestGiven s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBandGiven s)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    (hsep : M.AgentChoiceWellSeparatedGiven s a) (hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBoundGiven s a) (hreg : M.DiffUnderIntegralAtGiven s a)
    (hno : ¬ M.Eq16GivenAt a) {α : ℝ} (hα : ∀ᵐ p ∂M.ν, auxR4Mrs M (payoffAndFirst s) p = α) :
    ∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), M.StrictlyParetoDominatesGiven σ a' s a := by
  have ha : a ∈ M.A := interior_subset hinterior
  have hν : M.ν ≠ 0 := fun h => by
    have := (hM.density a ha).2
    rw [h, integral_zero_measure] at this
    norm_num at this
  obtain ⟨sstar, hs⟩ := aux_r4_payoffOnly_of_mrs_const hM hU hG hband hν hα
  have hAE := aux_r4_agentEU_payoffOnly hs
  have hPE := aux_r4_principalEU_payoffOnly hs
  have hfeas : M.IsFeasible (payoffOnly sstar) a := by
    refine ⟨⟨?_, fun b hb => ?_⟩, ?_, ?_, ?_⟩
    · filter_upwards [hsb.1.1.1, hs] with p h1 hp
      change sstar p.1 ∈ _
      rw [← hp]; exact h1
    · refine (hsb.1.1.2 b hb).congr ?_
      filter_upwards [hs] with p hp
      simp only [payoffOnly, payoffAndFirst, hp]
    · refine hsb.1.2.1.congr ?_
      filter_upwards [hs] with p hp
      simp only [payoffOnly, payoffAndFirst, hp]
    · rw [hAE]; exact hsb.1.2.2.1
    · rw [hAE]; exact hsb.1.2.2.2
  have hsbstar : M.IsSecondBest sstar a :=
    ⟨hfeas, fun s' a' hf => by rw [hPE]; exact hsb.2 (fun x _ => s' x) a' hf⟩
  have hbandstar : M.StrictlyInsideBand sstar := by
    filter_upwards [hband, hs] with p h hp
    rwa [← hp]
  have hregstar : M.DiffUnderIntegralAt sstar a := by
    refine ⟨hreg.1, ?_, ?_, hreg.2.2.2.1, hreg.2.2.2.2.1, ?_, ?_⟩
    · refine hreg.2.1.congr ?_
      filter_upwards [hs] with p hp
      rw [hp]
    · refine hreg.2.2.1.congr ?_
      filter_upwards [hs] with p hp
      rw [hp]
    · have e1 : (fun b => ∫ p, M.U (sstar p.1) * M.f p.1 p.2 b ∂M.ν) =
          fun b => ∫ p, M.U (s p.1 p.2.1) * M.f p.1 p.2 b ∂M.ν := by
        funext b
        refine integral_congr_ae ?_
        filter_upwards [hs] with p hp
        rw [hp]
      have e2 : ∫ p, M.U (sstar p.1) * M.fa p.1 p.2 a ∂M.ν =
          ∫ p, M.U (s p.1 p.2.1) * M.fa p.1 p.2 a ∂M.ν := by
        refine integral_congr_ae ?_
        filter_upwards [hs] with p hp
        rw [hp]
      rw [e1, e2]; exact hreg.2.2.2.2.2.1
    · have e2 : ∫ p, M.G (p.1 - sstar p.1) * M.fa p.1 p.2 a ∂M.ν =
          ∫ p, M.G (p.1 - s p.1 p.2.1) * M.fa p.1 p.2 a ∂M.ν := by
        refine integral_congr_ae ?_
        filter_upwards [hs] with p hp
        rw [hp]
      rw [hPE, e2]; exact hreg.2.2.2.2.2.2
  have hsepstar : M.AgentChoiceWellSeparated sstar a := by
    unfold AgentChoiceWellSeparated; rw [hAE]; exact hsep
  have hquadstar : M.AgentChoiceQuadraticGrowth sstar a := by
    unfold AgentChoiceQuadraticGrowth; rw [hAE]; exact hquad
  have hquadlbstar : M.AgentChoiceQuadraticLowerBound sstar a := by
    unfold AgentChoiceQuadraticLowerBound; rw [hAE]; exact hquadlb
  have hαstar : ∀ᵐ p ∂M.ν, auxGenMrs M sstar p.1 = α := by
    filter_upwards [hα, hs] with p h hp
    unfold auxGenMrs; rw [← hp]; exact h
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxGenSetup M sstar a D :=
    ⟨hM, hsbstar, hbandstar, hU, hinterior, hregstar, hDA, hAD, hDc⟩
  have hno16 : ¬ M.Eq16At a := fun ⟨hbar, hh⟩ => hno ⟨fun x _ => hbar x, hh⟩
  have hdom : ∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' sstar a := by
    rcases H.trichotomy hno16 with ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3⟩ |
        ⟨⟨α', hα'⟩, η, C, n, hm, hC0, hC, hn, h1, h2⟩
    · exact H.dominates_of_caseA hsepstar hquadstar hm hC0 hC hn h1 h2 h3
    · exact H.dominates_of_caseC hV hG hFa hsepstar hquadstar hquadlbstar hα' hm hC0 hC hn h1 h2
  obtain ⟨σ, a', h1, h2, h3, h4, h5⟩ := hdom
  refine ⟨σ, a', h1, h2, h3, ?_, ?_⟩
  · rw [← hPE]; exact h4
  · rw [← hAE]; exact h5

-- (Internal helper, not a book item.)
lemma aux_r4_dominates_of_mrs_nonconst (hM : M.Standing) {s : ℝ → Y₁ → ℝ} {a : ℝ}
    (hsb : M.IsSecondBestGiven s a) (hinterior : a ∈ interior M.A)
    (hband : M.StrictlyInsideBandGiven s) (hU : M.AgentMarginalUtilityNonneg)
    (hsep : M.AgentChoiceWellSeparatedGiven s a) (hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (hreg : M.DiffUnderIntegralAtGiven s a) (hno : ¬ M.Eq16GivenAt a)
    (hnc : ¬ ∃ α : ℝ, ∀ᵐ p ∂M.ν, auxR4Mrs M (payoffAndFirst s) p = α) :
    ∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), M.StrictlyParetoDominatesGiven σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR4Setup M (payoffAndFirst s) a D :=
    ⟨hM, hsb.1.1, hsb.1.2.1, hband, hU, hinterior, hreg.1, hDA, hAD, hDc⟩
  have hR : ∀ α β : ℝ, ¬ ∀ᵐ p ∂M.ν,
      M.fa p.1 p.2 a = (α + β * auxR4Mrs M (payoffAndFirst s) p) * M.f p.1 p.2 a := by
    intro α β h
    apply hno
    refine ⟨fun x y₁ => α + β * (deriv M.G (x - s x y₁) / deriv M.U (s x y₁)), ?_⟩
    filter_upwards [h, hM.support a (interior_subset hinterior)] with p hp hfp
    rw [hp, mul_div_cancel_right₀ _ hfp.ne']
    rfl
  rcases H.trichotomy hR with ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3⟩ | hc
  · exact H.dominates_of_caseA hsep hquad hm hC0 hC hn h1 h2 h3
  · exact absurd hc hnc

-- (Internal helper, not a book item.)
lemma aux_r4_dominates_of_informativeGiven (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    (hFa : M.FaNonpos) (h21g : M.InFootnote21ClassGiven) {s : ℝ → Y₁ → ℝ} {a : ℝ}
    (hsb : M.IsSecondBestGiven s a) (hinterior : a ∈ interior M.A)
    (hband : M.StrictlyInsideBandGiven s) (hG : M.PrincipalMarginalUtilityPos)
    (hA : IsPreconnected M.A) (hU : M.AgentMarginalUtilityNonneg)
    (hsep : M.AgentChoiceWellSeparatedGiven s a) (hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBoundGiven s a) (hreg : M.DiffUnderIntegralAtGiven s a)
    (hzf : M.ZeroFreeAlongActions) (hinf : IsInformativeGiven M.A M.ν M.f) :
    ∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), M.StrictlyParetoDominatesGiven σ a' s a := by
  have hno : ¬ M.Eq16GivenAt a := fun h =>
    h21g.elim (fun hall => hinf (aux_r4_noninformativeGiven_of_eq16Given hM hA hzf hall))
      (fun hnone => hnone a (interior_subset hinterior) h)
  by_cases hc : ∃ α : ℝ, ∀ᵐ p ∂M.ν, auxR4Mrs M (payoffAndFirst s) p = α
  · obtain ⟨α, hα⟩ := hc
    exact aux_r4_dominates_of_mrs_const hM hV hFa hsb hinterior hband hG hU hsep hquad hquadlb
      hreg hno hα
  · exact aux_r4_dominates_of_mrs_nonconst hM hsb hinterior hband hU hsep hquad hreg hno hc

end SignalModel

end Papers.Holmstrom1979
