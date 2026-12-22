/-
Holmström (1979), "Moral Hazard and Observability": *Remarks:* (1), printed p. 86. Full reference:
`papers/README.md`.
-/
import Papers.Holmstrom1979.NonseparableBestResponse
import Papers.Holmstrom1979.NonseparableTrichotomy

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_r1_location {k θ t e : ℝ} (hk : 0 < k) (hθ : 0 < θ) (ht : 0 < t)
    (h : k * e ^ 2 ≤ k * θ ^ 2 / (2 * (1 + θ)) * t * (t + e)) : e ≤ θ * t := by
  by_contra hc
  push Not at hc
  have hT : 0 < θ * t := by positivity
  have he0 : 0 < e := lt_trans hT hc
  have h2 : k * e ^ 2 * (2 * (1 + θ)) ≤ k * θ ^ 2 * t * (t + e) := by
    have hpos : 0 < 2 * (1 + θ) := by positivity
    have := mul_le_mul_of_nonneg_right h hpos.le
    calc k * e ^ 2 * (2 * (1 + θ)) ≤ k * θ ^ 2 / (2 * (1 + θ)) * t * (t + e) * (2 * (1 + θ)) :=
          this
      _ = k * θ ^ 2 * t * (t + e) := by field_simp
  have h3 : θ * t * (θ * t + θ * e) < e * (e + θ * e) := by
    have i1 : θ * t + θ * e < e + θ * e := by linarith
    calc θ * t * (θ * t + θ * e) < e * (θ * t + θ * e) :=
          mul_lt_mul_of_pos_right hc (by positivity)
      _ < e * (e + θ * e) := mul_lt_mul_of_pos_left i1 he0
  have h4 : k * θ ^ 2 * t * (t + e) = k * (θ * t * (θ * t + θ * e)) := by ring
  have h5 : k * (θ * t * (θ * t + θ * e)) < k * (e * (e + θ * e)) :=
    mul_lt_mul_of_pos_left h3 hk
  have h6 : k * (e * (e + θ * e)) = k * e ^ 2 * (1 + θ) := by ring
  have h7 : 0 < k * e ^ 2 * (1 + θ) := by positivity
  nlinarith

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma principal_rate' {c : ℝ} (hc : 0 < c) :
    ∃ rP > 0, ∀ b ∈ M.A, |b - a| < rP →
      |M.principalEU (payoffOnly s) b - M.principalEU (payoffOnly s) a -
        (∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) * (b - a)| ≤ c * |b - a| := by
  have hP := H.hreg.2.2.2.2.2.2
  have := hP.isLittleO.def hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 this)
  refine ⟨r, hr, fun b hb hab => ?_⟩
  have := hball (by rw [Real.dist_eq]; exact hab) hb
  simp only [Real.norm_eq_abs, smul_eq_mul] at this
  rwa [mul_comm (b - a)] at this

-- (Internal helper, not a book item.)
lemma ell_near {ψ : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hψm : AEStronglyMeasurable ψ M.ν) (hC0 : 0 ≤ C)
    (hC : ∀ᵐ p ∂M.ν, |ψ p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → ψ p = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
      |(∫ p, ψ p * M.f p.1 p.2 b ∂M.ν) - ∫ p, ψ p * M.f p.1 p.2 a ∂M.ν| ≤ ε := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  set F := ∫ p, ψ p * M.fa p.1 p.2 a ∂M.ν with hF
  set Z : ℝ := |F| + K * C + 1 with hZ
  have hZpos : 0 < Z := by positivity
  refine ⟨min (min (K⁻¹ / 2) 1) (ε / Z), by positivity, fun b hb hab => ?_⟩
  have hab1 : |b - a| < K⁻¹ := by
    have := hab.trans ((min_le_left _ _).trans (min_le_left _ _))
    have : 0 < K⁻¹ := inv_pos.2 hKpos
    linarith
  have hab2 : |b - a| ≤ 1 := hab.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hab3 : |b - a| ≤ ε / Z := hab.trans (min_le_right _ _)
  have hT := H.phi_taylor hψm hC0 hC hn hb hab1
  have e1 : |(∫ p, ψ p * M.f p.1 p.2 b ∂M.ν) - ∫ p, ψ p * M.f p.1 p.2 a ∂M.ν| ≤
      |F| * |b - a| + K * C * (b - a) ^ 2 := by
    have := abs_sub_abs_le_abs_sub ((∫ p, ψ p * M.f p.1 p.2 b ∂M.ν) -
      ∫ p, ψ p * M.f p.1 p.2 a ∂M.ν) (F * (b - a))
    rw [abs_mul] at this
    linarith
  have e2 : (b - a) ^ 2 ≤ |b - a| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (b - a)]
  have e3 : |F| * |b - a| + K * C * (b - a) ^ 2 ≤ Z * |b - a| := by
    have : K * C * (b - a) ^ 2 ≤ K * C * |b - a| := mul_le_mul_of_nonneg_left e2 (by positivity)
    nlinarith [abs_nonneg (b - a)]
  have e4 : Z * |b - a| ≤ ε := by
    rw [le_div_iff₀ hZpos] at hab3; linarith
  linarith

-- (Internal helper, not a book item.)
lemma dominates_caseA (hRE : auxR1RouteE M s a) (hRF : auxR1RouteF M a)
    (hRI : auxR1RouteI M s a) {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (h1 : 0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν)
    (h2 : ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 0)
    (h3 : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a ∂M.ν < 0) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  set mrs := fun x => SignalModel.auxGenMrs (M.auxR1Shadow a) s x with hmrs
  set ψ : ℝ × Y → ℝ := fun p => mrs p.1 * η p with hψ
  have hψm : AEStronglyMeasurable ψ M.ν := (H.aemeas_mrs.aestronglyMeasurable).mul hηm
  have hψC : ∀ᵐ p ∂M.ν, |ψ p| ≤ K * C := by
    filter_upwards [hC, hn] with p hCp hnp
    simp only [hψ, abs_mul]
    by_cases hpg : p ∈ auxR1Good M s a D n
    · exact mul_le_mul hpg.1.2.2.2.2.1 hCp (abs_nonneg _) hKpos.le
    · rw [hnp hpg, abs_zero, mul_zero]; positivity
  have hψn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → ψ p = 0 := by
    filter_upwards [hn] with p hnp hpg
    simp only [hψ, hnp hpg, mul_zero]
  set L₃ : ℝ := ∫ p, ψ p * M.f p.1 p.2 a ∂M.ν with hL₃
  have hL₃neg : L₃ < 0 := h3
  set R : ℝ := ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν with hR
  obtain ⟨k, hk, rq, hrq, hq⟩ := H.hquad
  set θ : ℝ := min 1 (-L₃ / (4 * (|R| + 1))) with hθ
  have hθpos : 0 < θ := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hθR : (|R| + 1) * θ ≤ -L₃ / 4 := by
    have := min_le_right 1 (-L₃ / (4 * (|R| + 1)))
    rw [← hθ] at this
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (|R| + 1))] at this
    nlinarith [abs_nonneg R]
  set ε : ℝ := k * θ ^ 2 / (2 * (1 + θ)) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨t₀, ht₀, ρN, hρN, hNE⟩ := H.near_expansion hηm hC0 hC hn hεpos
  obtain ⟨rI, hrI, hInt⟩ := H.integrable_near hRI
  obtain ⟨r₃, hr₃, hell⟩ := H.ell_near hψm (by positivity) hψC hψn (ε := -L₃ / 4) (by linarith)
  obtain ⟨rP, hrP, hPr⟩ := H.principal_rate' one_pos
  obtain ⟨ρw, hρw, hBR⟩ := H.best_response hRE hRF hηm hC0 hC hn
  set ρ : ℝ := min (min (min ρN rq) (min (rI / 2) r₃)) (min (rP / 2) ρw) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρN' : ρ ≤ ρN := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρq : ρ ≤ rq := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρI : ρ ≤ rI / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ ≤ r₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρP : ρ ≤ rP / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρw' : ρ ≤ ρw := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨t₁, ht₁, hBRt⟩ := hBR ρ hρpos hρw'
  have hPP := H.pert_principal hηm hC0 hC hn (ε := -L₃ / 4) (by linarith)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((∀ b ∈ M.A, Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν →
        Integrable (fun p => M.G (p.1 - SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) *
          M.f p.1 p.2 b) M.ν ∧
        |M.principalEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
          M.principalEU (payoffOnly s) b +
          t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 b ∂M.ν| ≤
            -L₃ / 4 * |t|) ∧
        t < t₀ ∧ t < t₁ ∧ t < K⁻¹ ^ 2 / 2 / (C + 1)) ∧ t ∈ Ioi 0 := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact hPP.and ((eventually_lt_nhds ht₀).and ((eventually_lt_nhds ht₁).and
      (eventually_lt_nhds (by positivity))))
  obtain ⟨t, ⟨hPt, htt₀, htt₁, htK⟩, htpos⟩ := hev.exists
  have ht : 0 < t := htpos
  have hta : |t| = t := abs_of_pos ht
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    rw [hta]; rw [lt_div_iff₀ (by linarith)] at htK; exact htK.le
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσdef
  obtain ⟨a', ha'I, hmax⟩ := hBRt t (by rw [hta]; exact htt₁.le)
  have ha'A : a' ∈ M.A := hmax.1
  have he : |a' - a| ≤ ρ := abs_le.2 ⟨by linarith [ha'I.1], by linarith [ha'I.2]⟩
  have hW := H.pert_agentEU_a hηm hC hn ht1
  -- location
  have hloc : |a' - a| ≤ θ * t := by
    have hq' := hq a' ha'A (he.trans hρq)
    have hN := hNE t (by rw [hta]; exact htt₀.le) a' ha'A (he.trans hρN')
    rw [h2, mul_zero, sub_zero] at hN
    have hge : M.agentEU σ a ≤ M.agentEU σ a' := hmax.2 a H.haA
    have hN' := (le_abs_self _).trans hN
    rw [hta] at hN'
    have hsq : (a' - a) ^ 2 = |a' - a| ^ 2 := (sq_abs _).symm
    rw [hsq] at hq'
    refine aux_r1_location hk hθpos ht ?_
    rw [← hε]
    nlinarith
  have hlocρ : |a' - a| < rI := by linarith [he, hρI]
  have hGs := hInt a' ha'A hlocρ
  obtain ⟨hint', hPa'⟩ := hPt a' ha'A hGs
  refine ⟨σ, a', H.pert_inClass hηm hC hn ht1, hint', hmax, ?_, ?_⟩
  · -- the principal
    have hrate := hPr a' ha'A (by linarith [he, hρP])
    have hl3 := hell a' ha'A (he.trans hρ3)
    rw [hta] at hPa'
    have hP1 : M.principalEU (payoffOnly s) a - (|R| + 1) * |a' - a| ≤
        M.principalEU (payoffOnly s) a' := by
      have i1 := neg_abs_le (M.principalEU (payoffOnly s) a' - M.principalEU (payoffOnly s) a -
        R * (a' - a))
      have i2 : -(|R| * |a' - a|) ≤ R * (a' - a) := by
        have := neg_abs_le (R * (a' - a)); rw [abs_mul] at this; exact this
      linarith
    have hP2 : (|R| + 1) * |a' - a| ≤ (|R| + 1) * (θ * t) :=
      mul_le_mul_of_nonneg_left hloc (by positivity)
    have hl3' : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a' ∂M.ν ≤
        L₃ + -L₃ / 4 := by
      have := le_abs_self ((∫ p, ψ p * M.f p.1 p.2 a' ∂M.ν) - L₃)
      change (∫ p, ψ p * M.f p.1 p.2 a' ∂M.ν) ≤ _
      linarith
    have hm1 := neg_abs_le (M.principalEU σ a' - M.principalEU (payoffOnly s) a' +
      t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a' ∂M.ν)
    have hm2 : t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p *
        M.f p.1 p.2 a' ∂M.ν ≤ t * (L₃ + -L₃ / 4) := mul_le_mul_of_nonneg_left hl3' ht.le
    have hθt : (|R| + 1) * (θ * t) ≤ -L₃ / 4 * t := by
      have := mul_le_mul_of_nonneg_right hθR ht.le; linarith
    have A1 : M.principalEU (payoffOnly s) a' - t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a)
        s p.1 * η p * M.f p.1 p.2 a' ∂M.ν - -L₃ / 4 * t ≤ M.principalEU σ a' := by
      linarith [hm1, hPa']
    have A3 : -L₃ / 4 * t = -(1 / 4) * (t * L₃) := by ring
    have A2' : t * (L₃ + -L₃ / 4) = 3 / 4 * (t * L₃) := by ring
    have A5 : t * L₃ < 0 := mul_neg_of_pos_of_neg ht hL₃neg
    rw [A3] at A1 hθt
    rw [A2'] at hm2
    linarith
  · -- the agent
    have hge : M.agentEU σ a ≤ M.agentEU σ a' := hmax.2 a H.haA
    rw [hW] at hge
    have := mul_pos ht h1
    linarith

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
lemma H_mono_Iic {z : ℝ} (hz : 0 < deriv (fun w => M.H w a) z) :
    MonotoneOn (fun w => M.H w a) (Iic z) := by
  have hanti := (SignalModel.aux_strictAnti_deriv_U H.std).antitone
  refine monotoneOn_of_deriv_nonneg (convex_Iic _) (H.hconc a H.haA).1.continuous.continuousOn
    (H.hconc a H.haA).1.differentiableOn fun w hw => ?_
  rw [interior_Iic] at hw
  have := hanti (le_of_lt hw)
  change deriv (fun w => M.H w a) z ≤ deriv (fun w => M.H w a) w at this
  linarith

-- (Internal helper, not a book item.)
lemma borch {α : ℝ} (hα : ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α) :
    ∃ S : Set ℝ, (∀ᵐ p ∂M.ν, p.1 ∈ S) ∧ 0 < α ∧
      MonotoneOn (fun x => M.G (x - s x) - M.G (-M.d)) S ∧
      (∀ x ∈ S, ∀ y ∈ S, M.G (x - s x) - M.G (-M.d) ≤ M.G (y - s y) - M.G (-M.d) →
        M.H (s x) a - M.H M.c a ≤ M.H (s y) a - M.H M.c a) ∧
      (∀ x ∈ S, 0 ≤ M.H (s x) a - M.H M.c a) ∧ (∀ x ∈ S, 0 ≤ M.G (x - s x) - M.G (-M.d)) := by
  have hanti := SignalModel.aux_strictAnti_deriv_U H.std
  have hGanti := SignalModel.aux_antitone_deriv_G H.std
  set S : Set ℝ := {x | SignalModel.auxGenMrs (M.auxR1Shadow a) s x = α ∧
    (M.c < s x ∧ s x < M.d + x) ∧ (∀ t ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - t)) ∧
    0 < deriv (fun w => M.H w a) (s x)} with hSdef
  have hS : ∀ᵐ p ∂M.ν, p.1 ∈ S := by
    filter_upwards [hα, H.hband, H.hG, H.hH1] with p h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hB : ∀ x ∈ S, deriv M.G (x - s x) = α * deriv (fun w => M.H w a) (s x) := by
    intro x hx
    have h := hx.1
    unfold SignalModel.auxGenMrs at h
    rw [← h]
    change deriv M.G (x - s x) = deriv M.G (x - s x) / deriv (fun w => M.H w a) (s x) *
      deriv (fun w => M.H w a) (s x)
    field_simp [hx.2.2.2.ne']
  have hν : M.ν ≠ 0 := by
    intro h0
    have := (H.hdens a H.haA).2
    rw [h0, integral_zero_measure] at this
    exact zero_ne_one this
  haveI : (ae M.ν).NeBot := ae_neBot.2 hν
  obtain ⟨p₀, hp₀⟩ := hS.exists
  have hαpos : 0 < α := by
    have hG0 := hp₀.2.2.1 (s p₀.1) ⟨hp₀.2.1.1.le, hp₀.2.1.2.le⟩
    rw [hB p₀.1 hp₀] at hG0
    exact pos_of_mul_pos_left hG0 hp₀.2.2.2.le
  have hstrict : ∀ x ∈ S, ∀ y ∈ S, x < y → x - s x < y - s y ∧ s x ≤ s y := by
    intro x hx y hy hxy
    have hkey : x - s x < y - s y := by
      by_contra hcon
      push Not at hcon
      have h1 : deriv M.G (x - s x) ≤ deriv M.G (y - s y) := hGanti hcon
      rw [hB x hx, hB y hy] at h1
      have h2 : deriv (fun w => M.H w a) (s x) ≤ deriv (fun w => M.H w a) (s y) :=
        le_of_mul_le_mul_left h1 hαpos
      have h3 : s y ≤ s x := by
        by_contra h; push Not at h; exact absurd h2 (not_le.mpr (hanti h))
      linarith
    refine ⟨hkey, ?_⟩
    have h1 : deriv M.G (y - s y) ≤ deriv M.G (x - s x) := hGanti hkey.le
    rw [hB x hx, hB y hy] at h1
    have h2 : deriv (fun w => M.H w a) (s y) ≤ deriv (fun w => M.H w a) (s x) :=
      le_of_mul_le_mul_left h1 hαpos
    by_contra h; push Not at h; exact absurd h2 (not_le.mpr (hanti h))
  have hGmonoI : ∀ y ∈ S, StrictMonoOn M.G (Icc (-M.d) (y - M.c)) := fun y hy =>
    SignalModel.aux_strictMonoOn_G H.std (lo := -M.d) (hi := y - M.c) (fun z hz => by
      have := hy.2.2.1 (y - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [sub_sub_cancel] at this
      exact this)
  have hGlt : ∀ x ∈ S, ∀ y ∈ S, x < y → M.G (x - s x) < M.G (y - s y) := by
    intro x hx y hy hxy
    have h := hstrict x hx y hy hxy
    exact hGmonoI y hy ⟨by linarith [hx.2.1.2], by linarith [hx.2.1.1]⟩
      ⟨by linarith [hy.2.1.2], by linarith [hy.2.1.1]⟩ h.1
  refine ⟨S, hS, hαpos, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only
    rcases eq_or_lt_of_le hxy with h | h
    · rw [h]
    · linarith [hGlt x hx y hy h]
  · intro x hx y hy hle
    have hle' : M.G (x - s x) ≤ M.G (y - s y) := by linarith
    rcases lt_or_ge y x with h | h
    · exact absurd hle' (not_le.mpr (hGlt y hy x hx h))
    · rcases eq_or_lt_of_le h with h' | h'
      · rw [h']
      · have h2 := (hstrict x hx y hy h').2
        have := H.H_mono_Iic hy.2.2.2 (show s x ∈ Iic (s y) from h2)
          (show s y ∈ Iic (s y) from mem_Iic.2 le_rfl) h2
        linarith
  · intro x hx
    have := H.H_mono_Iic hx.2.2.2 (show M.c ∈ Iic (s x) from hx.2.1.1.le)
      (show s x ∈ Iic (s x) from mem_Iic.2 le_rfl) hx.2.1.1.le
    simp only at this
    linarith
  · intro x hx
    have h1 : M.c < s x := hx.2.1.1
    have h2 : s x < M.d + x := hx.2.1.2
    have := (hGmonoI x hx).monotoneOn
      (show -M.d ∈ Icc (-M.d) (x - M.c) from ⟨le_rfl, by linarith⟩)
      (show x - s x ∈ Icc (-M.d) (x - M.c) from ⟨by linarith, by linarith⟩) (by linarith)
    linarith

-- (Internal helper, not a book item.)
lemma R_pos {α : ℝ} (hα : ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α) :
    0 < α ∧ 0 < ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν := by
  obtain ⟨S, hS, hαpos, hmono, hcomon, hψ₁0, hψ₂0⟩ := H.borch hα
  refine ⟨hαpos, ?_⟩
  have hfa0 := M.aux_r1_integral_fa H.hdens H.hinterior H.hreg
  have hlow := M.aux_r1_lowerTail_fa H.hFa H.hinterior H.hreg
  have hψ₁m : AEMeasurable (fun p : ℝ × Y => M.H (s p.1) a - M.H M.c a) M.ν :=
    (H.aemeas_H H.haA H.hsm).sub_const _
  have hψ₂m : AEMeasurable (fun p : ℝ × Y => M.G (p.1 - s p.1) - M.G (-M.d)) M.ν :=
    (H.hGconc.1.continuous.measurable.comp_aemeasurable
      (measurable_fst.aemeasurable.sub H.hsm)).sub_const _
  have i1 : Integrable (fun p => (M.H (s p.1) a - M.H M.c a) * M.fa p.1 p.2 a) M.ν := by
    have := H.hreg.2.1.sub (H.hreg.1.const_mul (M.H M.c a))
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply]; ring
  have i2 : Integrable (fun p => (M.G (p.1 - s p.1) - M.G (-M.d)) * M.fa p.1 p.2 a) M.ν := by
    have := H.hreg.2.2.1.sub (H.hreg.1.const_mul (M.G (-M.d)))
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply]; ring
  have hIC := M.aux_r1_ic_pos H.hdens H.hderiv H.hconc H.hA H.hH2 H.hzf H.hsb H.hinterior
    H.hband H.hH1 H.hquad H.hreg
  have e1 : ∫ p, (M.H (s p.1) a - M.H M.c a) * M.fa p.1 p.2 a ∂M.ν =
      ∫ p, M.H (s p.1) a * M.fa p.1 p.2 a ∂M.ν := by
    have j1 : Integrable (fun p => M.H (s p.1) a * M.fa p.1 p.2 a) M.ν := H.hreg.2.1
    have j2 : Integrable (fun p => M.H M.c a * M.fa p.1 p.2 a) M.ν := H.hreg.1.const_mul _
    have : (fun p : ℝ × Y => (M.H (s p.1) a - M.H M.c a) * M.fa p.1 p.2 a) =
        fun p : ℝ × Y => M.H (s p.1) a * M.fa p.1 p.2 a - M.H M.c a * M.fa p.1 p.2 a := by
      funext p; ring
    rw [this, integral_sub j1 j2, integral_const_mul, hfa0, mul_zero, sub_zero]
  have e2 : ∫ p, (M.G (p.1 - s p.1) - M.G (-M.d)) * M.fa p.1 p.2 a ∂M.ν =
      ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν := by
    have j1 : Integrable (fun p => M.G (p.1 - s p.1) * M.fa p.1 p.2 a) M.ν := H.hreg.2.2.1
    have j2 : Integrable (fun p => M.G (-M.d) * M.fa p.1 p.2 a) M.ν := H.hreg.1.const_mul _
    have : (fun p : ℝ × Y => (M.G (p.1 - s p.1) - M.G (-M.d)) * M.fa p.1 p.2 a) =
        fun p : ℝ × Y => M.G (p.1 - s p.1) * M.fa p.1 p.2 a - M.G (-M.d) * M.fa p.1 p.2 a := by
      funext p; ring
    rw [this, integral_sub j1 j2, integral_const_mul, hfa0, mul_zero, sub_zero]
  rw [← e1] at hIC
  rw [← e2]
  exact aux_gen_fosd_kernel_strict H.hreg.1 hfa0 hlow hS
    (ψ₁ := fun x => M.H (s x) a - M.H M.c a) (ψ₂ := fun x => M.G (x - s x) - M.G (-M.d))
    hψ₁m hψ₂m hmono hcomon hψ₁0 hψ₂0 i1 i2 hIC

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_r1_caseC_bump {Kq ε t h W0 Wh Δh : ℝ} (hKq : 0 < Kq) (ht : 0 < t)
    (hh : h = t / (4 * Kq)) (hε : ε ≤ 1 / (4 * (4 * Kq + 1)))
    (hql : W0 - Kq * h ^ 2 ≤ Wh) (hN : |Δh - t * h| ≤ ε * t * (t + h)) :
    W0 + t ^ 2 / (8 * Kq) ≤ Wh + Δh := by
  have hΔ : t * h - ε * t * (t + h) ≤ Δh := by
    have := neg_abs_le (Δh - t * h); linarith
  have e1 : t * h - Kq * h ^ 2 = 3 * t ^ 2 / (16 * Kq) := by rw [hh]; field_simp; ring
  have e2 : ε * t * (t + h) = ε * t ^ 2 * ((4 * Kq + 1) / (4 * Kq)) := by
    rw [hh]; field_simp
  have e3 : ε * t ^ 2 * ((4 * Kq + 1) / (4 * Kq)) ≤ t ^ 2 / (16 * Kq) := by
    have hq : 0 < (4 * Kq + 1) / (4 * Kq) := by positivity
    calc ε * t ^ 2 * ((4 * Kq + 1) / (4 * Kq))
        ≤ 1 / (4 * (4 * Kq + 1)) * t ^ 2 * ((4 * Kq + 1) / (4 * Kq)) := by gcongr
      _ = t ^ 2 / (16 * Kq) := by field_simp; ring
  have e4 : 3 * t ^ 2 / (16 * Kq) - t ^ 2 / (16 * Kq) = t ^ 2 / (8 * Kq) := by
    field_simp; ring
  linarith

-- (Internal helper, not a book item.)
lemma aux_r1_caseC_loc {k Kq ε t e : ℝ} (hk : 0 < k) (hKq : 0 < Kq) (ht : 0 < t)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεB : ε * (2 + 3 / k) ≤ 1 / (16 * Kq))
    (hstar : t ^ 2 / (8 * Kq) ≤ -k * e ^ 2 + t * e + ε * t ^ 2 + ε * t * |e|) :
    t / (16 * Kq) ≤ e ∧ |e| ≤ (1 + 3 / k) * t := by
  set E := |e| with hE
  have hE0 : 0 ≤ E := abs_nonneg _
  have hee : e ^ 2 = E ^ 2 := (sq_abs e).symm
  have hle : e ≤ E := le_abs_self e
  have hq0 : 0 ≤ t ^ 2 / (8 * Kq) := by positivity
  have hup : E ≤ (1 + 3 / k) * t := by
    have h1 : k * E ^ 2 ≤ (1 + ε) * t * E + ε * t ^ 2 := by
      rw [hee] at hstar
      have : t * e ≤ t * E := mul_le_mul_of_nonneg_left hle ht.le
      nlinarith
    have h3k : 0 ≤ 3 / k := by positivity
    rcases le_or_gt E t with hEt | hEt
    · nlinarith
    · have hEpos : 0 < E := lt_trans ht hEt
      have h2 : ε * t ^ 2 ≤ ε * t * E := by
        have := mul_le_mul_of_nonneg_left hEt.le (mul_nonneg hε0 ht.le)
        nlinarith
      have h3 : k * E ≤ (1 + 2 * ε) * t := by
        have : k * E * E ≤ (1 + 2 * ε) * t * E := by nlinarith
        exact le_of_mul_le_mul_right this hEpos
      have h4 : (1 + 2 * ε) * t ≤ 3 * t := by nlinarith
      have h5 : E ≤ 3 / k * t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hk]; linarith
      nlinarith
  refine ⟨?_, hup⟩
  have h6 : ε * t * E ≤ ε * t * ((1 + 3 / k) * t) :=
    mul_le_mul_of_nonneg_left hup (mul_nonneg hε0 ht.le)
  have h7 : ε * t ^ 2 + ε * t * ((1 + 3 / k) * t) = ε * (2 + 3 / k) * t ^ 2 := by ring
  have h8 : ε * (2 + 3 / k) * t ^ 2 ≤ 1 / (16 * Kq) * t ^ 2 :=
    mul_le_mul_of_nonneg_right hεB (sq_nonneg t)
  have h9 : 0 ≤ k * e ^ 2 := by positivity
  have h10 : t ^ 2 / (16 * Kq) ≤ t * e := by
    have e1 : t ^ 2 / (8 * Kq) - 1 / (16 * Kq) * t ^ 2 = t ^ 2 / (16 * Kq) := by
      field_simp; ring
    linarith
  have e2 : t ^ 2 / (16 * Kq) = t * (t / (16 * Kq)) := by ring
  rw [e2] at h10
  exact le_of_mul_le_mul_left h10 ht

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_r1_taylor_abs {X F d KC : ℝ} (hKC : 0 ≤ KC) (hd : |d| ≤ 1)
    (h : |X - F * d| ≤ KC * d ^ 2) : |X| ≤ (|F| + KC) * |d| := by
  have i1 := abs_sub_abs_le_abs_sub X (F * d)
  rw [abs_mul] at i1
  have i2 : d ^ 2 ≤ |d| := by rw [← sq_abs]; nlinarith [abs_nonneg d]
  have i3 : KC * d ^ 2 ≤ KC * |d| := mul_le_mul_of_nonneg_left i2 hKC
  nlinarith

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- (Internal helper, not a book item.)
lemma dominates_caseC (hRE : auxR1RouteE M s a) (hRF : auxR1RouteF M a)
    (hRI : auxR1RouteI M s a) {α : ℝ}
    (hα : ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α)
    {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (h1 : ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0)
    (h2 : ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 1) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨hαpos, hRpos⟩ := H.R_pos hα
  set R : ℝ := ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν with hR
  obtain ⟨k, hk, rq, hrq, hq⟩ := H.hquad
  obtain ⟨Kq, hKq, rql, hrql, hql⟩ := H.hquadlb
  set Fη : ℝ := ∫ p, η p * M.fa p.1 p.2 a ∂M.ν with hFη
  set B₁ : ℝ := 1 + 3 / k with hB₁
  have hB₁pos : 0 < B₁ := by positivity
  set ε : ℝ := min (1 / (4 * (4 * Kq + 1))) (min 1 (1 / (16 * Kq * (2 + 3 / k)))) with hε
  have hεpos : 0 < ε := by positivity
  have hεA : ε ≤ 1 / (4 * (4 * Kq + 1)) := min_le_left _ _
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεB : ε * (2 + 3 / k) ≤ 1 / (16 * Kq) := by
    have h : ε ≤ 1 / (16 * Kq * (2 + 3 / k)) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < 2 + 3 / k := by positivity
    calc ε * (2 + 3 / k) ≤ 1 / (16 * Kq * (2 + 3 / k)) * (2 + 3 / k) :=
          mul_le_mul_of_nonneg_right h hpos.le
      _ = 1 / (16 * Kq) := by field_simp
  obtain ⟨t₀, ht₀, ρN, hρN, hNE⟩ := H.near_expansion hηm hC0 hC hn hεpos
  obtain ⟨rI, hrI, hInt⟩ := H.integrable_near hRI
  obtain ⟨rP, hrP, hPr⟩ := H.principal_rate' (c := R / 2) (by linarith)
  obtain ⟨ρw, hρw, hBR⟩ := H.best_response hRE hRF hηm hC0 hC hn
  obtain ⟨ρ₀, hρ₀, hsub₀⟩ := H.window
  set ρ : ℝ := min (min (min ρN rq) (min (rI / 2) (rP / 2))) (min ρw (min 1 (K⁻¹ / 2))) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρN' : ρ ≤ ρN := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρq : ρ ≤ rq := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρI : ρ ≤ rI / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρP : ρ ≤ rP / 2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρw' : ρ ≤ ρw := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρK : ρ ≤ K⁻¹ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨t₁, ht₁, hBRt⟩ := hBR ρ hρpos hρw'
  set Q : ℝ := α * (|Fη| + K * C) * B₁ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set εP : ℝ := R / (64 * Kq) with hεP
  have hεPpos : 0 < εP := by positivity
  have hPP := H.pert_principal hηm hC0 hC hn hεPpos
  set hm : ℝ := min (min ρN rql) ρ₀ with hhm
  have hmpos : 0 < hm := by positivity
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((∀ b ∈ M.A, Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν →
        Integrable (fun p => M.G (p.1 - SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) *
          M.f p.1 p.2 b) M.ν ∧
        |M.principalEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
          M.principalEU (payoffOnly s) b +
          t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 b ∂M.ν| ≤
            εP * |t|) ∧
        t < t₀ ∧ t < t₁ ∧ t < K⁻¹ ^ 2 / 2 / (C + 1) ∧ t < 4 * Kq * hm ∧ t * (Q + 1) < εP) ∧
        t ∈ Ioi 0 := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hc : Tendsto (fun t : ℝ => t * (Q + 1)) (𝓝 0) (𝓝 (0 * (Q + 1))) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at hc
    exact hPP.and ((eventually_lt_nhds ht₀).and ((eventually_lt_nhds ht₁).and
      ((eventually_lt_nhds (by positivity)).and ((eventually_lt_nhds (by positivity)).and
        (hc.eventually (eventually_lt_nhds hεPpos))))))
  obtain ⟨t, ⟨hPt, htt₀, htt₁, htK, hth, htQ⟩, htpos⟩ := hev.exists
  have ht : 0 < t := htpos
  have hta : |t| = t := abs_of_pos ht
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    rw [hta]; rw [lt_div_iff₀ (by linarith)] at htK; exact htK.le
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσdef
  obtain ⟨a', ha'I, hmax⟩ := hBRt t (by rw [hta]; exact htt₁.le)
  have ha'A : a' ∈ M.A := hmax.1
  have he : |a' - a| ≤ ρ := abs_le.2 ⟨by linarith [ha'I.1], by linarith [ha'I.2]⟩
  have hW := H.pert_agentEU_a hηm hC hn ht1
  have hΔa : M.agentEU σ a - M.agentEU (payoffOnly s) a = 0 := by rw [hW, h1]; ring
  -- the test point
  set h : ℝ := t / (4 * Kq) with hh
  have hhpos : 0 < h := by positivity
  have hhm : h < hm := by rw [hh, div_lt_iff₀ (by positivity)]; linarith
  have hhN : h ≤ ρN := hhm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhq : h ≤ rql := hhm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh0 : h ≤ ρ₀ := hhm.le.trans (min_le_right _ _)
  have hb₁A : a + h ∈ M.A := hsub₀ ⟨by linarith, by linarith⟩
  have hah : |a + h - a| = h := by rw [add_sub_cancel_left, abs_of_pos hhpos]
  have hN1 := hNE t (by rw [hta]; exact htt₀.le) (a + h) hb₁A (by rw [hah]; exact hhN)
  rw [hΔa, h2, hah, hta, add_sub_cancel_left, mul_one, sub_zero] at hN1
  have hql' := hql (a + h) hb₁A (by rw [hah]; exact hhq)
  rw [add_sub_cancel_left] at hql'
  have hbump := aux_r1_caseC_bump hKq ht hh hεA hql' hN1
  have hge : M.agentEU σ (a + h) ≤ M.agentEU σ a' := hmax.2 (a + h) hb₁A
  have hagent : M.agentEU (payoffOnly s) a + t ^ 2 / (8 * Kq) ≤ M.agentEU σ a' := by linarith
  -- location
  have hN2 := hNE t (by rw [hta]; exact htt₀.le) a' ha'A (he.trans hρN')
  rw [hΔa, h2, hta, mul_one, sub_zero] at hN2
  have hq' := hq a' ha'A (he.trans hρq)
  have hstar : t ^ 2 / (8 * Kq) ≤ -k * (a' - a) ^ 2 + t * (a' - a) + ε * t ^ 2 +
      ε * t * |a' - a| := by
    have i1 := le_abs_self (M.agentEU σ a' - M.agentEU (payoffOnly s) a' - t * (a' - a))
    have e1 : ε * t * (t + |a' - a|) = ε * t ^ 2 + ε * t * |a' - a| := by ring
    rw [e1] at hN2
    have e2 : -k * (a' - a) ^ 2 + t * (a' - a) + ε * t ^ 2 + ε * t * |a' - a| =
        -(k * (a' - a) ^ 2) + t * (a' - a) + (ε * t ^ 2 + ε * t * |a' - a|) := by ring
    rw [e2]
    linarith
  obtain ⟨hlo, hup⟩ := aux_r1_caseC_loc hk hKq ht hεpos.le hε1 hεB hstar
  have he'pos : 0 < a' - a := lt_of_lt_of_le (by positivity) hlo
  -- the principal
  have hGs := hInt a' ha'A (by linarith [he, hρI])
  obtain ⟨hint', hPa'⟩ := hPt a' ha'A hGs
  rw [hta] at hPa'
  have hmrs : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a' ∂M.ν =
      α * ∫ p, η p * M.f p.1 p.2 a' ∂M.ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hα] with p hp
    rw [hp]; ring
  have hphi := H.phi_taylor hηm hC0 hC hn ha'A (by
    have : 0 < K⁻¹ := inv_pos.2 hKpos
    linarith [he, hρK])
  rw [h1, sub_zero] at hphi
  have he1 : |a' - a| ≤ 1 := he.trans hρ1
  have hphi' : |∫ p, η p * M.f p.1 p.2 a' ∂M.ν| ≤ (|Fη| + K * C) * |a' - a| :=
    aux_r1_taylor_abs (by positivity) he1 hphi
  have hsmall : |t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p *
      M.f p.1 p.2 a' ∂M.ν| ≤ Q * t ^ 2 := by
    rw [hmrs, abs_mul, abs_mul, hta, abs_of_pos hαpos]
    have i1 : (|Fη| + K * C) * |a' - a| ≤ (|Fη| + K * C) * (B₁ * t) :=
      mul_le_mul_of_nonneg_left hup (by positivity)
    have i2 : α * |∫ p, η p * M.f p.1 p.2 a' ∂M.ν| ≤ α * ((|Fη| + K * C) * (B₁ * t)) :=
      mul_le_mul_of_nonneg_left (hphi'.trans i1) hαpos.le
    have e : t * (α * ((|Fη| + K * C) * (B₁ * t))) = Q * t ^ 2 := by rw [hQ]; ring
    calc t * (α * |∫ p, η p * M.f p.1 p.2 a' ∂M.ν|) ≤ t * (α * ((|Fη| + K * C) * (B₁ * t))) :=
          mul_le_mul_of_nonneg_left i2 ht.le
      _ = Q * t ^ 2 := e
  have hrate := hPr a' ha'A (by linarith [he, hρP])
  rw [abs_of_pos he'pos] at hrate
  refine ⟨σ, a', H.pert_inClass hηm hC hn ht1, hint', hmax, ?_, ?_⟩
  · have r1 := neg_abs_le (M.principalEU (payoffOnly s) a' - M.principalEU (payoffOnly s) a -
      R * (a' - a))
    have r2 := neg_abs_le (M.principalEU σ a' - M.principalEU (payoffOnly s) a' +
      t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a' ∂M.ν)
    have r3 := le_abs_self (t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p *
      M.f p.1 p.2 a' ∂M.ν)
    have r4 : R / 2 * (t / (16 * Kq)) ≤ R / 2 * (a' - a) :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have r5 : R / 2 * (t / (16 * Kq)) = 2 * (εP * t) := by rw [hεP]; field_simp; ring
    have r6a : Q * t < εP := by
      have e : t * (Q + 1) = Q * t + t := by ring
      linarith
    have r6 : Q * t ^ 2 < εP * t := by
      calc Q * t ^ 2 = (Q * t) * t := by ring
        _ < εP * t := mul_lt_mul_of_pos_right r6a ht
    have r7 : R * (a' - a) - R / 2 * (a' - a) = R / 2 * (a' - a) := by ring
    linarith
  · have : 0 < t ^ 2 / (8 * Kq) := by positivity
    linarith

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)

open TopologicalSpace in
-- (Internal helper, not a book item.)
lemma aux_r1_dominates_of_routeFacts (hdens : M.Density) (hderiv : M.DerivsWellDefined)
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
    (hRE : M.auxR1RouteE s a) (hRF : M.auxR1RouteF a) (hRI : M.auxR1RouteI s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  rcases H.trichotomy with ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3⟩ |
      ⟨⟨α, hα⟩, η, C, n, hm, hC0, hC, hn, h1, h2⟩
  · exact H.dominates_caseA hRE hRF hRI hm hC0 hC hn h1 h2 h3
  · exact H.dominates_caseC hRE hRF hRI hα hm hC0 hC hn h1 h2

end GeneralSignalModel

end Papers.Holmstrom1979
