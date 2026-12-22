/-
Holmström (1979), "Moral Hazard and Observability": *Proposition 3.*, printed p. 84; *Proof:*,
printed pp. 85–86. Full reference: `papers/README.md`.
-/
import Papers.Holmstrom1979.Informativeness
import Papers.Holmstrom1979.SharingRulePerturbation

open MeasureTheory Set Filter Topology TopologicalSpace

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxGenSetup

variable {M : SignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxGenSetup M s a D)
include H

-- (Internal helper, not a book item.)
lemma dominates_of_caseA (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a)
    {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η p = 0)
    (h1 : 0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν) (h2 : ∫ p, η p * M.fa p.1 p.2 a ∂M.ν = 0)
    (h3 : ∫ p, auxGenMrs M s p.1 * η p * M.f p.1 p.2 a ∂M.ν < 0) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  set δ := ∫ p, η p * M.f p.1 p.2 a ∂M.ν with hδ
  set L := ∫ p, auxGenMrs M s p.1 * η p * M.f p.1 p.2 a ∂M.ν with hL
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  have hKi : 0 < K⁻¹ := inv_pos.2 hKpos
  obtain ⟨k, hk, rq, hrq, hq⟩ := hquad
  set ε0 := min (K⁻¹ / 2) rq with hε0
  have hε0pos : 0 < ε0 := lt_min (by positivity) hrq
  obtain ⟨δ0, hδ0, hsep0⟩ := hsep ε0 hε0pos
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((∀ b ∈ M.A, Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν →
        Integrable (fun p => M.G (p.1 - auxGenPert M s η t p.1 p.2) * M.f p.1 p.2 b) M.ν ∧
        |M.principalEU (auxGenPert M s η t) b - M.principalEU (payoffOnly s) b +
          t * ∫ p, auxGenMrs M s p.1 * η p * M.f p.1 p.2 b ∂M.ν| ≤ (-L / 2) * |t|) ∧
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
  set σ := auxGenPert M s η t with hσ
  have hW : ∀ b ∈ M.A, M.agentEU σ b = M.agentEU (payoffOnly s) b +
      t * ∫ p, η p * M.f p.1 p.2 b ∂M.ν := fun b hb => H.pert_agentEU hηm hC hn hwin' hb
  obtain ⟨hint, hPa⟩ := hP a H.haA H.sb.1.2.1
  refine ⟨σ, a, H.pert_inClass hηm hC hn hwin', hint, ⟨H.haA, fun b hb => ?_⟩, ?_, ?_⟩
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
    have := neg_abs_le (M.principalEU σ a - M.principalEU (payoffOnly s) a + t * L)
    have hL0 : 0 < -L * t / 2 := by have := mul_pos (neg_pos.2 h3) ht; linarith
    nlinarith
  · rw [hW a H.haA]
    have := mul_pos ht h1
    linarith

end AuxGenSetup

end SignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y]

-- (Internal helper, not a book item.)
def auxGenCap (σ : ℝ → Y → ℝ) (N : ℝ) : ℝ → Y → ℝ := fun x y => min (σ x y) N

namespace AuxGenSetup

variable {M : SignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxGenSetup M s a D)
include H

-- (Internal helper, not a book item.)
lemma borch (hG : M.PrincipalMarginalUtilityPos) {α : ℝ}
    (hα : ∀ᵐ p ∂M.ν, auxGenMrs M s p.1 = α) :
    ∃ S : Set ℝ, (∀ᵐ p ∂M.ν, p.1 ∈ S) ∧ 0 < α ∧
      (∀ x ∈ S, deriv M.G (x - s x) = α * deriv M.U (s x)) ∧
      (∀ x ∈ S, M.c < s x ∧ s x < M.d + x) ∧
      (∀ x ∈ S, ∀ t ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - t)) ∧
      (∀ x ∈ S, ∀ t ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U t) ∧
      MonotoneOn (fun x => M.G (x - s x)) S ∧
      (∀ x ∈ S, ∀ y ∈ S, M.G (x - s x) ≤ M.G (y - s y) → M.U (s x) ≤ M.U (s y)) ∧
      (∀ x ∈ S, M.U M.c ≤ M.U (s x)) ∧ (∀ x ∈ S, M.G (-M.d) ≤ M.G (x - s x)) := by
  have hanti := aux_strictAnti_deriv_U H.std
  have hGanti := aux_antitone_deriv_G H.std
  set S : Set ℝ := {x | auxGenMrs M s x = α ∧ (M.c < s x ∧ s x < M.d + x) ∧
    (∀ t ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - t)) ∧
    (∀ t ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U t)} with hSdef
  have hS : ∀ᵐ p ∂M.ν, p.1 ∈ S := by
    filter_upwards [hα, H.band, hG, H.hU] with p h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hUpos : ∀ x ∈ S, 0 < deriv M.U (s x) := fun x hx =>
    lt_of_le_of_lt (hx.2.2.2 (M.d + x) ⟨by linarith [hx.2.1.1, hx.2.1.2], le_rfl⟩)
      (hanti hx.2.1.2)
  have hB : ∀ x ∈ S, deriv M.G (x - s x) = α * deriv M.U (s x) := by
    intro x hx
    have h := hx.1
    unfold auxGenMrs at h
    rw [← h]; field_simp [(hUpos x hx).ne']
  have hν : M.ν ≠ 0 := by
    intro h0
    have := (H.std.density a H.haA).2
    rw [h0, integral_zero_measure] at this
    exact zero_ne_one this
  haveI : (ae M.ν).NeBot := ae_neBot.2 hν
  obtain ⟨p₀, hp₀⟩ := hS.exists
  have hαpos : 0 < α := by
    have hG0 := hp₀.2.2.1 (s p₀.1) ⟨hp₀.2.1.1.le, hp₀.2.1.2.le⟩
    rw [hB p₀.1 hp₀] at hG0
    exact pos_of_mul_pos_left hG0 (hUpos p₀.1 hp₀).le
  have hstrict : ∀ x ∈ S, ∀ y ∈ S, x < y → x - s x < y - s y ∧ s x ≤ s y := by
    intro x hx y hy hxy
    have hkey : x - s x < y - s y := by
      by_contra hcon
      push Not at hcon
      have h1 : deriv M.G (x - s x) ≤ deriv M.G (y - s y) := hGanti hcon
      rw [hB x hx, hB y hy] at h1
      have h2 : deriv M.U (s x) ≤ deriv M.U (s y) := le_of_mul_le_mul_left h1 hαpos
      have h3 : s y ≤ s x := by
        by_contra h; push Not at h; exact absurd h2 (not_le.mpr (hanti h))
      linarith
    refine ⟨hkey, ?_⟩
    have h1 : deriv M.G (y - s y) ≤ deriv M.G (x - s x) := hGanti hkey.le
    rw [hB x hx, hB y hy] at h1
    have h2 : deriv M.U (s y) ≤ deriv M.U (s x) := le_of_mul_le_mul_left h1 hαpos
    by_contra h; push Not at h; exact absurd h2 (not_le.mpr (hanti h))
  have hGmonoI : ∀ y ∈ S, StrictMonoOn M.G (Icc (-M.d) (y - M.c)) := fun y hy =>
    aux_strictMonoOn_G H.std (lo := -M.d) (hi := y - M.c) (fun z hz => by
      have := hy.2.2.1 (y - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
  have hUmonoI : ∀ y ∈ S, StrictMonoOn M.U (Icc M.c (M.d + y)) := fun y hy =>
    aux_strictMonoOn_U H.std hy.2.2.2
  have hGlt : ∀ x ∈ S, ∀ y ∈ S, x < y → M.G (x - s x) < M.G (y - s y) := by
    intro x hx y hy hxy
    have h := hstrict x hx y hy hxy
    exact hGmonoI y hy ⟨by linarith [hx.2.1.2], by linarith [hx.2.1.1]⟩
      ⟨by linarith [hy.2.1.2], by linarith [hy.2.1.1]⟩ h.1
  refine ⟨S, hS, hαpos, hB, fun x hx => hx.2.1, fun x hx => hx.2.2.1, fun x hx => hx.2.2.2,
    ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with h | h
    · rw [h]
    · exact (hGlt x hx y hy h).le
  · intro x hx y hy hle
    rcases lt_or_ge y x with h | h
    · exact absurd hle (not_le.mpr (hGlt y hy x hx h))
    · rcases eq_or_lt_of_le h with h' | h'
      · rw [h']
      · have h2 := (hstrict x hx y hy h').2
        exact (hUmonoI y hy).monotoneOn ⟨hx.2.1.1.le, by linarith [hx.2.1.2]⟩
          ⟨hy.2.1.1.le, hy.2.1.2.le⟩ h2
  · intro x hx
    exact (hUmonoI x hx).monotoneOn ⟨le_rfl, by linarith [hx.2.1.1, hx.2.1.2]⟩
      ⟨hx.2.1.1.le, hx.2.1.2.le⟩ hx.2.1.1.le
  · intro x hx
    exact (hGmonoI x hx).monotoneOn ⟨le_rfl, by linarith [hx.2.1.1, hx.2.1.2]⟩
      ⟨by linarith [hx.2.1.2], by linarith [hx.2.1.1]⟩ (by linarith [hx.2.1.2])

-- (Internal helper, not a book item.)
lemma cap_props {σ : ℝ → Y → ℝ} (hσm : AEMeasurable (fun p => σ p.1 p.2) M.ν)
    (hσJ : ∀ᵐ p ∂M.ν, σ p.1 p.2 ∈ auxGenJ M) (hσd : ∀ᵐ p ∂M.ν, σ p.1 p.2 ≤ M.d + p.1)
    (hσU : ∀ b ∈ M.A, Integrable (fun p => M.U (σ p.1 p.2) * M.f p.1 p.2 b) M.ν)
    {N : ℝ} (hN : M.c ≤ N) :
    M.InClass (auxGenCap σ N) ∧
      AEStronglyMeasurable (fun p => M.U (auxGenCap σ N p.1 p.2)) M.ν ∧
      (∃ B, ∀ᵐ p ∂M.ν, |M.U (auxGenCap σ N p.1 p.2)| ≤ B) ∧
      (∀ᵐ p ∂M.ν, auxGenCap σ N p.1 p.2 ∈ auxGenJ M ∧ auxGenCap σ N p.1 p.2 ≤ σ p.1 p.2 ∧
        M.U M.c ≤ M.U (auxGenCap σ N p.1 p.2) ∧
        M.U (auxGenCap σ N p.1 p.2) ≤ M.U (σ p.1 p.2)) ∧
      (∀ b ∈ M.A, M.agentEU (auxGenCap σ N) b ≤ M.agentEU σ b) := by
  have hUc := aux_continuous_U H.std
  have hmonoJ := (aux_gen_strictMonoOn_U_J H.std).monotoneOn
  have hanti := aux_strictAnti_deriv_U H.std
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := M.c) (b := N)).exists_bound_of_continuousOn
    hUc.continuousOn
  have hcapm : AEMeasurable (fun p => auxGenCap σ N p.1 p.2) M.ν := hσm.min aemeasurable_const
  have hUm : AEStronglyMeasurable (fun p => M.U (auxGenCap σ N p.1 p.2)) M.ν :=
    (hUc.measurable.comp_aemeasurable hcapm).aestronglyMeasurable
  have hpt : ∀ᵐ p ∂M.ν, auxGenCap σ N p.1 p.2 ∈ auxGenJ M ∧ auxGenCap σ N p.1 p.2 ≤ σ p.1 p.2 ∧
      M.U M.c ≤ M.U (auxGenCap σ N p.1 p.2) ∧
      M.U (auxGenCap σ N p.1 p.2) ≤ M.U (σ p.1 p.2) := by
    filter_upwards [hσJ] with p hp
    have hJ := aux_gen_mem_J.1 hp
    have hle : auxGenCap σ N p.1 p.2 ≤ σ p.1 p.2 := min_le_left _ _
    have hge : M.c ≤ auxGenCap σ N p.1 p.2 := le_min hJ.1 hN
    have hcapJ : auxGenCap σ N p.1 p.2 ∈ auxGenJ M :=
      aux_gen_mem_J.2 ⟨hge, hJ.2.trans (hanti.antitone hle)⟩
    have hcJ : M.c ∈ auxGenJ M := aux_gen_mem_J.2 ⟨le_rfl, hJ.2.trans (hanti.antitone hJ.1)⟩
    exact ⟨hcapJ, hle, hmonoJ hcJ hcapJ hge, hmonoJ hcapJ hp hle⟩
  have hbd : ∀ᵐ p ∂M.ν, |M.U (auxGenCap σ N p.1 p.2)| ≤ B := by
    filter_upwards [hσJ] with p hp
    have hJ := aux_gen_mem_J.1 hp
    have := hB (auxGenCap σ N p.1 p.2) ⟨le_min hJ.1 hN, min_le_right _ _⟩
    rwa [Real.norm_eq_abs] at this
  have hint : ∀ b ∈ M.A, Integrable (fun p => M.U (auxGenCap σ N p.1 p.2) * M.f p.1 p.2 b) M.ν :=
    fun b hb => by
      have := (H.std.density b hb).1.bdd_mul hUm (c := B)
        (hbd.mono fun p hp => by rwa [Real.norm_eq_abs])
      exact this
  refine ⟨⟨?_, hint⟩, hUm, ⟨B, hbd⟩, hpt, fun b hb => ?_⟩
  · filter_upwards [hpt, hσd] with p hp hd
    exact ⟨(aux_gen_mem_J.1 hp.1).1, hp.2.1.trans hd⟩
  · rw [aux_gen_agentEU_eq H.std hb (hint b hb), aux_gen_agentEU_eq H.std hb (hσU b hb)]
    have : ∫ p, M.U (auxGenCap σ N p.1 p.2) * M.f p.1 p.2 b ∂M.ν ≤
        ∫ p, M.U (σ p.1 p.2) * M.f p.1 p.2 b ∂M.ν := by
      refine integral_mono_ae (hint b hb) (hσU b hb) ?_
      filter_upwards [hpt, H.std.support b hb] with p hp hfp
      exact mul_le_mul_of_nonneg_right hp.2.2.2 hfp.le
    linarith

-- (Internal helper, not a book item.)
lemma cap_tendsto {σ : ℝ → Y → ℝ} (hσm : AEMeasurable (fun p => σ p.1 p.2) M.ν)
    (hσJ : ∀ᵐ p ∂M.ν, σ p.1 p.2 ∈ auxGenJ M) (hσd : ∀ᵐ p ∂M.ν, σ p.1 p.2 ≤ M.d + p.1)
    (hσU : ∀ b ∈ M.A, Integrable (fun p => M.U (σ p.1 p.2) * M.f p.1 p.2 b) M.ν)
    {b : ℝ} (hb : b ∈ M.A) :
    Tendsto (fun N : ℕ => M.agentEU σ b - M.agentEU (auxGenCap σ N) b) atTop (𝓝 0) := by
  have hUc := aux_continuous_U H.std
  have hfb := (H.std.density b hb).1
  have hev : ∀ᶠ N : ℕ in atTop, M.c ≤ (N : ℝ) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M.c
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact hN₀.trans (by exact_mod_cast hN)
  set F : ℕ → ℝ × Y → ℝ := fun N p =>
    (M.U (σ p.1 p.2) - M.U (auxGenCap σ N p.1 p.2)) * M.f p.1 p.2 b with hF
  have hlim : Tendsto (fun N : ℕ => ∫ p, F N p ∂M.ν) atTop (𝓝 (∫ p, (0 : ℝ) ∂M.ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p => (M.U (σ p.1 p.2) - M.U M.c) * M.f p.1 p.2 b) ?_ ?_ ?_ ?_
    · filter_upwards with N
      exact (((hUc.measurable.comp_aemeasurable hσm).sub
        (hUc.measurable.comp_aemeasurable (hσm.min aemeasurable_const))).mul
        hfb.aemeasurable).aestronglyMeasurable
    · filter_upwards [hev] with N hN
      obtain ⟨-, -, -, hpt, -⟩ := H.cap_props hσm hσJ hσd hσU hN
      filter_upwards [hpt, H.std.support b hb] with p hp hfp
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp, abs_of_nonneg (by linarith [hp.2.2.2])]
      exact mul_le_mul_of_nonneg_right (by linarith [hp.2.2.1]) hfp.le
    · refine ((hσU b hb).sub (hfb.const_mul (M.U M.c))).congr
        (Eventually.of_forall fun p => ?_)
      simp only [Pi.sub_apply]; ring
    · filter_upwards with p
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (σ p.1 p.2)
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have : auxGenCap σ N p.1 p.2 = σ p.1 p.2 :=
        min_eq_left (hN₀.trans (by exact_mod_cast hN))
      simp only [hF, this, sub_self, zero_mul]
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with N hN
  obtain ⟨⟨-, hint⟩, -⟩ := H.cap_props hσm hσJ hσd hσU hN
  rw [aux_gen_agentEU_eq H.std hb (hint b hb), aux_gen_agentEU_eq H.std hb (hσU b hb)]
  have e : ∫ p, F N p ∂M.ν = (∫ p, M.U (σ p.1 p.2) * M.f p.1 p.2 b ∂M.ν) -
      ∫ p, M.U (auxGenCap σ N p.1 p.2) * M.f p.1 p.2 b ∂M.ν := by
    rw [← integral_sub (hσU b hb) (hint b hb)]
    congr 1; funext p; simp only [hF]; ring
  rw [e]; ring

end AuxGenSetup

end SignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_gen_bump {W0 Wb Φb θ Kq KC h : ℝ} (hθ : 0 < θ) (hKq : 0 < Kq)
    (hh : h = θ / (4 * Kq)) (hθK : θ * KC ≤ Kq) (hql : W0 - Kq * h ^ 2 ≤ Wb)
    (hPhi : h - KC * h ^ 2 ≤ Φb) :
    W0 + θ ^ 2 / (8 * Kq) ≤ Wb + θ * Φb := by
  subst hh
  have e5 : θ * (θ / (4 * Kq) - KC * (θ / (4 * Kq)) ^ 2) ≤ θ * Φb :=
    mul_le_mul_of_nonneg_left hPhi hθ.le
  have e3 : θ * KC * (θ / (4 * Kq)) ^ 2 ≤ Kq * (θ / (4 * Kq)) ^ 2 :=
    mul_le_mul_of_nonneg_right hθK (sq_nonneg _)
  have e1 : θ * (θ / (4 * Kq) - KC * (θ / (4 * Kq)) ^ 2) =
      θ ^ 2 / (4 * Kq) - θ * KC * (θ / (4 * Kq)) ^ 2 := by ring
  have e2 : Kq * (θ / (4 * Kq)) ^ 2 = θ ^ 2 / (16 * Kq) := by field_simp; ring
  have e6 : θ ^ 2 / (8 * Kq) = θ ^ 2 / (4 * Kq) - θ ^ 2 / (16 * Kq) - θ ^ 2 / (16 * Kq) := by
    field_simp; ring
  linarith

-- (Internal helper, not a book item.)
lemma aux_gen_location {W0 W'' Ws'' Φ'' θ k Kq KC e : ℝ} (hθ : 0 < θ) (hk : 0 < k)
    (hKq : 0 < Kq) (hθk : θ * KC ≤ k / 2) (hKC : 0 ≤ KC)
    (hlow : W0 + θ ^ 2 / (16 * Kq) ≤ W'') (hup : W'' ≤ Ws'' + θ * Φ'')
    (hq : Ws'' + k * e ^ 2 ≤ W0) (hT : |Φ'' - e| ≤ KC * e ^ 2) :
    θ / (16 * Kq) ≤ e ∧ 0 < e ∧ e ≤ 2 * θ / k ∧ Φ'' ≤ 2 * e := by
  have hPhi_hi : Φ'' ≤ e + KC * e ^ 2 := by
    have := le_abs_self (Φ'' - e); linarith
  have h7 : θ * Φ'' ≤ θ * e + θ * KC * e ^ 2 := by
    have := mul_le_mul_of_nonneg_left hPhi_hi hθ.le; nlinarith
  have h8 : θ * KC * e ^ 2 ≤ k / 2 * e ^ 2 := mul_le_mul_of_nonneg_right hθk (sq_nonneg _)
  have hcomb : θ ^ 2 / (16 * Kq) + k / 2 * e ^ 2 ≤ θ * e := by linarith
  have hk2 : 0 ≤ k / 2 * e ^ 2 := mul_nonneg (by positivity) (sq_nonneg e)
  have hθ2 : 0 ≤ θ ^ 2 / (16 * Kq) := by positivity
  have he_lo : θ / (16 * Kq) ≤ e := by
    have h0 : θ * (θ / (16 * Kq)) ≤ θ * e := by
      have e10 : θ * (θ / (16 * Kq)) = θ ^ 2 / (16 * Kq) := by ring
      rw [e10]; linarith
    exact le_of_mul_le_mul_left h0 hθ
  have hepos : 0 < e := lt_of_lt_of_le (by positivity) he_lo
  have he_hi : e ≤ 2 * θ / k := by
    have h0 : e * (k / 2 * e) ≤ e * θ := by
      have e11 : e * (k / 2 * e) = k / 2 * e ^ 2 := by ring
      have e12 : e * θ = θ * e := by ring
      rw [e11, e12]; linarith
    have h' : k / 2 * e ≤ θ := le_of_mul_le_mul_left h0 hepos
    rw [le_div_iff₀ hk]; linarith
  have hKCe : KC * e ≤ 1 := by
    calc KC * e ≤ KC * (2 * θ / k) := mul_le_mul_of_nonneg_left he_hi hKC
      _ = 2 * (θ * KC) / k := by ring
      _ ≤ 2 * (k / 2) / k := by gcongr
      _ = 1 := by field_simp
  refine ⟨he_lo, hepos, he_hi, ?_⟩
  have h' : KC * e ^ 2 ≤ e := by
    calc KC * e ^ 2 = (KC * e) * e := by ring
      _ ≤ 1 * e := mul_le_mul_of_nonneg_right hKCe hepos.le
      _ = e := one_mul e
  linarith

-- (Internal helper, not a book item.)
lemma aux_gen_gain {P0 P'' Pθ P' Φ'' θ α γ ε1 e Kq : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hγ : 0 < γ)
    (hKq : 0 < Kq) (hε1 : ε1 = γ / (32 * Kq)) (hθα : 2 * α * θ ≤ γ / 4)
    (he_lo : θ / (16 * Kq) ≤ e) (hepos : 0 < e) (hPhi : Φ'' ≤ 2 * e)
    (hrate : P0 + γ * e ≤ P'') (hexp : |Pθ - P'' + θ * (α * Φ'')| ≤ ε1 * θ) (hPle : Pθ ≤ P') :
    P0 < P' := by
  have hlow := neg_abs_le (Pθ - P'' + θ * (α * Φ''))
  have hA2 : θ * (α * Φ'') ≤ (2 * α * θ) * e := by
    calc θ * (α * Φ'') ≤ θ * (α * (2 * e)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPhi hα.le) hθ.le
      _ = (2 * α * θ) * e := by ring
  have hA3 : (2 * α * θ) * e ≤ γ / 4 * e := mul_le_mul_of_nonneg_right hθα hepos.le
  have hA4 : ε1 * θ ≤ γ / 2 * e := by
    have : γ / 2 * (θ / (16 * Kq)) ≤ γ / 2 * e := mul_le_mul_of_nonneg_left he_lo (by positivity)
    have e7 : ε1 * θ = γ / 2 * (θ / (16 * Kq)) := by rw [hε1]; field_simp; ring
    linarith
  have hA5 : 0 < γ / 4 * e := by positivity
  linarith

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxGenSetup

variable {M : SignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxGenSetup M s a D)
include H

-- (Internal helper, not a book item.)
lemma cap_principal {α : ℝ} (hαpos : 0 < α) {S : Set ℝ} (hS : ∀ᵐ p ∂M.ν, p.1 ∈ S)
    (hB : ∀ x ∈ S, deriv M.G (x - s x) = α * deriv M.U (s x))
    (hGS : ∀ x ∈ S, ∀ t ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - t))
    {σ : ℝ → Y → ℝ} (hσm : AEMeasurable (fun p => σ p.1 p.2) M.ν)
    (hσJ : ∀ᵐ p ∂M.ν, σ p.1 p.2 ∈ auxGenJ M) (hσd : ∀ᵐ p ∂M.ν, σ p.1 p.2 ≤ M.d + p.1)
    (hσc : M.InClass σ) {N : ℝ} (hN : M.c ≤ N) {b : ℝ} (hb : b ∈ M.A)
    (hintσ : Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 b) M.ν)
    (hGs : Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν) :
    Integrable (fun p => M.G (p.1 - auxGenCap σ N p.1 p.2) * M.f p.1 p.2 b) M.ν ∧
      M.principalEU σ b ≤ M.principalEU (auxGenCap σ N) b := by
  obtain ⟨hσ'c, -, -, hpt', -⟩ := H.cap_props hσm hσJ hσd hσc.2 hN
  have hfb := (H.std.density b hb).1
  have hGc := aux_continuous_G H.std
  have hσ'm : AEMeasurable (fun p => auxGenCap σ N p.1 p.2) M.ν := hσm.min aemeasurable_const
  have hlowpt : ∀ᵐ p ∂M.ν, M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 b ≤
      M.G (p.1 - auxGenCap σ N p.1 p.2) * M.f p.1 p.2 b := by
    filter_upwards [hS, hσJ, hσd, hpt', H.std.support b hb] with p hpS hpJ hpd hp' hfp
    refine mul_le_mul_of_nonneg_right ?_ hfp.le
    have hGm := aux_strictMonoOn_G H.std (lo := -M.d) (hi := p.1 - M.c) (fun z hz => by
      have := hGS p.1 hpS (p.1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
    have hc1 := (aux_gen_mem_J.1 hpJ).1
    have hc2 := (aux_gen_mem_J.1 hp'.1).1
    exact hGm.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith [hp'.2.1], by linarith⟩ (by linarith [hp'.2.1])
  have hhighpt : ∀ᵐ p ∂M.ν, M.G (p.1 - auxGenCap σ N p.1 p.2) * M.f p.1 p.2 b ≤
      (M.G (p.1 - s p.1) + α * (M.U (s p.1) - M.U (auxGenCap σ N p.1 p.2))) * M.f p.1 p.2 b := by
    filter_upwards [hS, H.std.support b hb] with p hpS hfp
    refine mul_le_mul_of_nonneg_right ?_ hfp.le
    exact aux_gen_le_of_borch (aux_concaveOn_G H.std) H.std.principal_concave.1
      (aux_concaveOn_U H.std) H.std.agent_riskAverse.1 hαpos.le (hB p.1 hpS)
  have hhighI : Integrable (fun p => (M.G (p.1 - s p.1) + α * (M.U (s p.1) -
      M.U (auxGenCap σ N p.1 p.2))) * M.f p.1 p.2 b) M.ν := by
    have hs' : Integrable (fun p => M.U (s p.1) * M.f p.1 p.2 b) M.ν := H.sb.1.1.2 b hb
    refine ((hGs.add ((hs'.sub (hσ'c.2 b hb)).const_mul α))).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hint' : Integrable (fun p => M.G (p.1 - auxGenCap σ N p.1 p.2) * M.f p.1 p.2 b) M.ν :=
    integrable_of_le_of_le (((hGc.measurable.comp_aemeasurable
      (measurable_fst.aemeasurable.sub hσ'm)).mul hfb.aemeasurable).aestronglyMeasurable)
      hlowpt hhighpt hintσ hhighI
  exact ⟨hint', integral_mono_ae hintσ hint' hlowpt⟩

end AuxGenSetup

end SignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxGenSetup

variable {M : SignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxGenSetup M s a D)
include H

-- (Internal helper, not a book item.)
lemma dominates_of_caseC_step (hV : M.MarginalDisutilityPos)
    {α : ℝ} (hαpos : 0 < α) {S : Set ℝ} (hS : ∀ᵐ p ∂M.ν, p.1 ∈ S)
    (hB : ∀ x ∈ S, deriv M.G (x - s x) = α * deriv M.U (s x))
    (hGS : ∀ x ∈ S, ∀ t ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - t))
    {γ r₄ : ℝ} (hγ : 0 < γ)
    (hrate : ∀ b ∈ M.A, a < b → b < a + r₄ →
      M.principalEU (payoffOnly s) a + γ * (b - a) ≤ M.principalEU (payoffOnly s) b)
    {r₅ : ℝ} (hr₅' : ∀ ⦃y : ℝ⦄, dist y a < r₅ →
      Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 y) M.ν)
    {k Kq KC ρ δ0 θ ε1 : ℝ} (hk : 0 < k) (hKq : 0 < Kq) (hKC : 0 ≤ KC) (hρpos : 0 < ρ)
    (hρ4 : ρ ≤ r₄ / 2) (hρ5 : ρ ≤ r₅ / 2) (hKsub : Icc (a - ρ) (a + ρ) ⊆ M.A)
    (hq : ∀ b ∈ M.A, |b - a| ≤ ρ →
      M.agentEU (payoffOnly s) b + k * (b - a) ^ 2 ≤ M.agentEU (payoffOnly s) a)
    (hql : ∀ b ∈ M.A, |b - a| ≤ ρ →
      M.agentEU (payoffOnly s) a - Kq * (b - a) ^ 2 ≤ M.agentEU (payoffOnly s) b)
    (hsep0 : ∀ b ∈ M.A, ρ ≤ |b - a| →
      M.agentEU (payoffOnly s) b + δ0 ≤ M.agentEU (payoffOnly s) a)
    (hθ : 0 < θ) (hε1 : ε1 = γ / (32 * Kq)) {Φ : ℝ → ℝ} {Cη : ℝ}
    (hΦb : ∀ b ∈ M.A, |Φ b| ≤ Cη) (hθδ' : θ * Cη < δ0) (hθk' : θ * KC ≤ k / 2)
    (hθK' : θ * KC ≤ Kq) (hθα' : 2 * α * θ ≤ γ / 4) (hθρ : θ < 4 * Kq * ρ)
    (hTay : ∀ b ∈ M.A, |b - a| ≤ ρ → |Φ b - (b - a)| ≤ KC * (b - a) ^ 2)
    {σ : ℝ → Y → ℝ} (hσm : AEMeasurable (fun p => σ p.1 p.2) M.ν)
    (hσJ : ∀ᵐ p ∂M.ν, σ p.1 p.2 ∈ auxGenJ M) (hσd : ∀ᵐ p ∂M.ν, σ p.1 p.2 ≤ M.d + p.1)
    (hσc : M.InClass σ)
    (hWθ : ∀ b ∈ M.A, M.agentEU σ b = M.agentEU (payoffOnly s) b + θ * Φ b)
    (hPθ : ∀ b ∈ M.A, Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν →
      Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 b) M.ν ∧
      |M.principalEU σ b - M.principalEU (payoffOnly s) b + θ * (α * Φ b)| ≤ ε1 * θ) :
    ∃ (σ' : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ' a' s a := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = θ / (4 * Kq) := ⟨_, rfl⟩
  have hhpos : 0 < h := by rw [hh]; positivity
  have hhρ : h ≤ ρ := by
    rw [hh, div_le_iff₀ (by positivity)]; linarith only [hθρ]
  have hb₁K : a + h ∈ Icc (a - ρ) (a + ρ) :=
    ⟨by linarith only [hhpos, hρpos], by linarith only [hhρ]⟩
  have hb₁A : a + h ∈ M.A := hKsub hb₁K
  have hah : |a + h - a| ≤ ρ := by rw [add_sub_cancel_left, abs_of_pos hhpos]; exact hhρ
  have hW1 : M.agentEU (payoffOnly s) a + θ ^ 2 / (8 * Kq) ≤ M.agentEU σ (a + h) := by
    have hql' := hql (a + h) hb₁A hah
    have hT := hTay (a + h) hb₁A hah
    rw [add_sub_cancel_left] at hql' hT
    have hPhi_lo : h - KC * h ^ 2 ≤ Φ (a + h) := by
      have := neg_abs_le (Φ (a + h) - h); linarith only [this, hT]
    rw [hWθ (a + h) hb₁A]
    exact aux_gen_bump hθ hKq hh hθK' hql' hPhi_lo
  have hcapT := H.cap_tendsto hσm hσJ hσd hσc.2 hb₁A
  have hevN : ∀ᶠ N : ℕ in atTop, M.agentEU σ (a + h) - M.agentEU (auxGenCap σ N) (a + h) <
      θ ^ 2 / (16 * Kq) ∧ M.c ≤ (N : ℝ) := by
    refine (hcapT.eventually (eventually_lt_nhds (by positivity))).and ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M.c
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact hN₀.trans (by exact_mod_cast hN)
  obtain ⟨N, hNcap, hNc⟩ := hevN.exists
  obtain ⟨hσ'c, hUm, ⟨B, hbd⟩, -, hWle⟩ := H.cap_props hσm hσJ hσd hσc.2 hNc
  have hcapP := fun b hb hint hGs => H.cap_principal hαpos hS hB hGS hσm hσJ hσd hσc hNc
    (b := b) hb hint hGs
  set σ' := auxGenCap σ (N : ℝ) with hσ'
  clear_value σ'
  obtain ⟨a'', ha''K, hmax⟩ := aux_gen_exists_max_on_Icc hρpos.le hKsub
    (fun b hb => aux_gen_agentEU_continuousWithinAt H.std hV hUm hbd hb)
  have ha''A : a'' ∈ M.A := hKsub ha''K
  have hWa'' : M.agentEU (payoffOnly s) a + θ ^ 2 / (16 * Kq) ≤ M.agentEU σ' a'' := by
    have h1' : M.agentEU σ' (a + h) ≤ M.agentEU σ' a'' := hmax hb₁K
    have e : θ ^ 2 / (16 * Kq) = θ ^ 2 / (8 * Kq) - θ ^ 2 / (16 * Kq) := by field_simp; ring
    linarith only [h1', e, hNcap, hW1]
  have hargmax : Rubinstein.Lecture03.IsArgmax (M.agentEU σ') M.A a'' := by
    refine ⟨ha''A, fun b hb => ?_⟩
    by_cases hbK : b ∈ Icc (a - ρ) (a + ρ)
    · exact hmax hbK
    · have hfar : ρ ≤ |b - a| := by
        by_contra hc; push Not at hc
        apply hbK; rw [abs_lt] at hc
        exact ⟨by linarith only [hc.1], by linarith only [hc.2]⟩
      have h4 := hsep0 b hb hfar
      have h5 : θ * Φ b ≤ θ * Cη :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hΦb b hb)) hθ.le
      have h6 := hWle b hb
      rw [hWθ b hb] at h6
      have : 0 < θ ^ 2 / (16 * Kq) := by positivity
      linarith only [h4, h5, h6, this, hWa'', hθδ']
  have heρ : |a'' - a| ≤ ρ := by
    rw [abs_le]; constructor <;> linarith only [ha''K.1, ha''K.2]
  have hup : M.agentEU σ' a'' ≤ M.agentEU (payoffOnly s) a'' + θ * Φ a'' := by
    have h6 := hWle a'' ha''A; rwa [hWθ a'' ha''A] at h6
  obtain ⟨he_lo, hepos, -, hPhi2⟩ := aux_gen_location hθ hk hKq hθk' hKC hWa'' hup
    (hq a'' ha''A heρ) (hTay a'' ha''A heρ)
  have hGa'' : Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 a'') M.ν :=
    hr₅' (show dist a'' a < r₅ by
      rw [Real.dist_eq]; linarith only [heρ, hρ5, hρpos])
  obtain ⟨hintθ, hexp⟩ := hPθ a'' ha''A hGa''
  obtain ⟨hint', hPle⟩ := hcapP a'' ha''A hintθ hGa''
  have hrate' := hrate a'' ha''A (by linarith only [hepos])
    (by linarith only [heρ, hρ4, hρpos, le_abs_self (a'' - a)])
  refine ⟨σ', a'', hσ'c, hint', hargmax,
    aux_gen_gain hθ hαpos hγ hKq hε1 hθα' he_lo hepos hPhi2 hrate' hexp hPle, ?_⟩
  have : 0 < θ ^ 2 / (16 * Kq) := by positivity
  linarith only [this, hWa'']

-- (Internal helper, not a book item.)
lemma dominates_of_caseC (hV : M.MarginalDisutilityPos) (hG : M.PrincipalMarginalUtilityPos)
    (hFa : M.FaNonpos) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    {α : ℝ} (hα : ∀ᵐ p ∂M.ν, auxGenMrs M s p.1 = α)
    {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η p = 0)
    (h1 : ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0) (h2 : ∫ p, η p * M.fa p.1 p.2 a ∂M.ν = 1) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨S, hS, hαpos, hB, -, hGS, -, hGmono, hcomon, hU0, hG0⟩ := H.borch hG hα
  have hP' := aux_gen_principal_rate H.std hV hFa s a H.sb H.int hquad hquadlb H.reg H.hsm hS
    hGmono hcomon hU0 hG0
  obtain ⟨γ, hγ, r₄, hr₄, hrate⟩ := aux_gen_principal_rate_of_pos s a H.int H.reg hP'
  obtain ⟨r₅, hr₅, hr₅'⟩ :=
    Metric.eventually_nhds_iff.1 (aux_gen_integrable_near s a H.sb H.int H.reg hP'.ne')
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (n : ℝ) + 1 := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  obtain ⟨k, hk, rq, hrq, hq⟩ := hquad
  obtain ⟨Kq, hKq, rl, hrl, hql⟩ := hquadlb
  obtain ⟨r₀, hr₀, hnhds⟩ := aux_mem_nhds_of_mem_interior H.int
  obtain ⟨ρ, hρpos, hρK, hρq, hρl, hρ0, hρ4, hρ5⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ K⁻¹ / 2 ∧ ρ ≤ rq ∧
      ρ ≤ rl ∧ ρ ≤ r₀ / 2 ∧ ρ ≤ r₄ / 2 ∧ ρ ≤ r₅ / 2 :=
    ⟨min (min (K⁻¹ / 2) rq) (min rl (min (r₀ / 2) (min (r₄ / 2) (r₅ / 2)))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))⟩
  have hKsub : Icc (a - ρ) (a + ρ) ⊆ M.A := by
    intro b hb
    have : |b - a| < r₀ := by
      rw [abs_lt]; constructor <;> linarith only [hb.1, hb.2, hρ0, hρpos]
    exact mem_of_mem_nhds (hnhds b this)
  obtain ⟨δ0, hδ0, hsep0⟩ := hsep ρ hρpos
  obtain ⟨ε1, hε1⟩ : ∃ ε1 : ℝ, ε1 = γ / (32 * Kq) := ⟨_, rfl⟩
  have hε1pos : 0 < ε1 := by rw [hε1]; positivity
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      ((∀ b ∈ M.A, Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν →
        Integrable (fun p => M.G (p.1 - auxGenPert M s η θ p.1 p.2) * M.f p.1 p.2 b) M.ν ∧
        |M.principalEU (auxGenPert M s η θ) b - M.principalEU (payoffOnly s) b +
          θ * ∫ p, auxGenMrs M s p.1 * η p * M.f p.1 p.2 b ∂M.ν| ≤ ε1 * |θ|) ∧
        |θ| * (C + 1) < K⁻¹ ^ 2 / 2 ∧ θ < δ0 / (C + 1) ∧ θ < k / (2 * (K * C) + 1) ∧
        θ < Kq / (K * C + 1) ∧ θ < 4 * Kq * ρ ∧ θ < γ / (8 * α)) ∧ θ ∈ Ioi 0 := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hc : Tendsto (fun t : ℝ => |t| * (C + 1)) (𝓝 0) (𝓝 (|0| * (C + 1))) :=
      (continuous_abs.mul continuous_const).tendsto 0
    rw [abs_zero, zero_mul] at hc
    exact (H.pert_principal hηm hC0 hC hn hε1pos).and
      ((hc.eventually (eventually_lt_nhds (by positivity))).and
      ((eventually_lt_nhds (by positivity : (0 : ℝ) < δ0 / (C + 1))).and
      ((eventually_lt_nhds (by positivity : (0 : ℝ) < k / (2 * (K * C) + 1))).and
      ((eventually_lt_nhds (by positivity : (0 : ℝ) < Kq / (K * C + 1))).and
      ((eventually_lt_nhds (by positivity : (0 : ℝ) < 4 * Kq * ρ)).and
        (eventually_lt_nhds (by positivity : (0 : ℝ) < γ / (8 * α))))))))
  obtain ⟨θ, ⟨hPθ, hwin, hθδ, hθk, hθK, hθρ, hθα⟩, hθpos⟩ := hev.exists
  have hθ : 0 < θ := hθpos
  have hwin' : |θ| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2 := by rw [← hK]; exact hwin.le
  have hθδ' : θ * C < δ0 := by
    have h' := (lt_div_iff₀ (by positivity : (0 : ℝ) < C + 1)).1 hθδ
    have e : θ * (C + 1) = θ * C + θ := by ring
    linarith only [h', e, hθ]
  have hθk' : θ * (K * C) ≤ k / 2 := by
    have h' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K * C) + 1)).1 hθk
    have e : θ * (2 * (K * C) + 1) = 2 * (θ * (K * C)) + θ := by ring
    linarith only [h', e, hθ]
  have hθK' : θ * (K * C) ≤ Kq := by
    have h' := (lt_div_iff₀ (by positivity : (0 : ℝ) < K * C + 1)).1 hθK
    have e : θ * (K * C + 1) = θ * (K * C) + θ := by ring
    linarith only [h', e, hθ]
  have hθα' : 2 * α * θ ≤ γ / 4 := by
    have h' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * α)).1 hθα
    have e : θ * (8 * α) = 4 * (2 * α * θ) := by ring
    linarith only [h', e]
  have hpae := H.pert_ae hC hn hwin'
  have hTay : ∀ b ∈ M.A, |b - a| ≤ ρ →
      |(∫ p, η p * M.f p.1 p.2 b ∂M.ν) - (b - a)| ≤ K * C * (b - a) ^ 2 := by
    intro b hb hab
    have hab' : |b - a| < ((n : ℝ) + 1)⁻¹ := by
      rw [← hK]; have := inv_pos.2 hKpos; linarith only [hab, hρK, this]
    have := H.phi_taylor hηm hC0 hC hn hb hab'
    rwa [h1, h2, one_mul, sub_zero, ← hK] at this
  refine H.dominates_of_caseC_step hV hαpos hS hB hGS hγ hrate hr₅' hk hKq (by positivity)
    hρpos hρ4 hρ5 hKsub (fun b hb hb' => hq b hb (hb'.trans hρq))
    (fun b hb hb' => hql b hb (hb'.trans hρl)) hsep0 hθ hε1
    (Φ := fun b => ∫ p, η p * M.f p.1 p.2 b ∂M.ν) (Cη := C)
    (fun b hb => H.phi_abs_le hC hb) hθδ' hθk' hθK' hθα' hθρ hTay
    (H.pert_aemeasurable hηm hC hn hwin') (hpae.mono fun p hp => hp.2.2.1)
    (hpae.mono fun p hp => hp.2.2.2.1) (H.pert_inClass hηm hC hn hwin')
    (fun b hb => H.pert_agentEU hηm hC hn hwin' hb) ?_
  intro b hb hGs
  obtain ⟨hint, hexp⟩ := hPθ b hb hGs
  refine ⟨hint, ?_⟩
  have hmα : ∫ p, auxGenMrs M s p.1 * η p * M.f p.1 p.2 b ∂M.ν =
      α * ∫ p, η p * M.f p.1 p.2 b ∂M.ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hα] with p hp
    rw [hp]; ring
  rwa [hmα, abs_of_pos hθ] at hexp

end AuxGenSetup

end SignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y]

-- (Internal helper, not a book item.)
lemma aux_gen_ratio_const {M : SignalModel Y} (hM : M.Standing) (hA : IsPreconnected M.A)
    {D : Set ℝ} (hDA : D ⊆ M.A) (hAD : M.A ⊆ closure D)
    {p q : ℝ × Y} (hp : ∀ b ∈ M.A, 0 < M.f p.1 p.2 b) (hq : ∀ b ∈ M.A, 0 < M.f q.1 q.2 b)
    (hscore : ∀ b ∈ D, M.fa p.1 p.2 b / M.f p.1 p.2 b = M.fa q.1 q.2 b / M.f q.1 q.2 b)
    {b₀ b : ℝ} (hb₀ : b₀ ∈ M.A) (hb : b ∈ M.A) :
    M.f p.1 p.2 b * M.f q.1 q.2 b₀ = M.f q.1 q.2 b * M.f p.1 p.2 b₀ := by
  set r : ℝ → ℝ := fun c => Real.log (M.f p.1 p.2 c) - Real.log (M.f q.1 q.2 c) with hr
  set S : ℝ → ℝ := fun c => M.fa p.1 p.2 c / M.f p.1 p.2 c - M.fa q.1 q.2 c / M.f q.1 q.2 c
    with hS
  have hderiv : ∀ c ∈ M.A, HasDerivWithinAt r (S c) M.A c := by
    intro c hc
    have h1 := ((hM.derivs_wellDefined c hc).2 p.1 p.2).1
    have h2 := ((hM.derivs_wellDefined c hc).2 q.1 q.2).1
    exact (h1.log (hp c hc).ne').sub (h2.log (hq c hc).ne')
  have hcont : ∀ c ∈ M.A, ContinuousWithinAt S M.A c := by
    intro c hc
    have hfp := ((hM.derivs_wellDefined c hc).2 p.1 p.2).1.continuousWithinAt
    have hfq := ((hM.derivs_wellDefined c hc).2 q.1 q.2).1.continuousWithinAt
    have hgp := ((hM.derivs_wellDefined c hc).2 p.1 p.2).2.continuousWithinAt
    have hgq := ((hM.derivs_wellDefined c hc).2 q.1 q.2).2.continuousWithinAt
    exact (hgp.div hfp (hp c hc).ne').sub (hgq.div hfq (hq c hc).ne')
  have hS0 : ∀ c ∈ M.A, S c = 0 := by
    intro c hc
    haveI : (𝓝[D] c).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hAD hc)
    have ht : Tendsto S (𝓝[D] c) (𝓝 (S c)) := ((hcont c hc).mono hDA).tendsto
    have ht0 : Tendsto S (𝓝[D] c) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with d hd
      simp only [hS, hscore d hd, sub_self]
    exact tendsto_nhds_unique ht ht0
  have hconv : Convex ℝ M.A := hA.ordConnected.convex
  have hle := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := r) (f' := S) (C := 0)
    hderiv (fun c hc => by simp [hS0 c hc]) hb₀ hb
  have hreq : r b = r b₀ := by
    have h0 : ‖r b - r b₀‖ ≤ 0 := by simpa using hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hpb := hp b hb
  have hqb := hq b hb
  have hpb₀ := hp b₀ hb₀
  have hqb₀ := hq b₀ hb₀
  have hlog : Real.log (M.f p.1 p.2 b * M.f q.1 q.2 b₀) =
      Real.log (M.f q.1 q.2 b * M.f p.1 p.2 b₀) := by
    rw [Real.log_mul hpb.ne' hqb₀.ne', Real.log_mul hqb.ne' hpb₀.ne']
    simp only [hr] at hreq
    linarith
  exact Real.log_injOn_pos (mul_pos hpb hqb₀) (mul_pos hqb hpb₀) hlog

-- (Internal helper, not a book item.)
lemma aux_gen_noninformative_of_eq16 {M : SignalModel Y} (hM : M.Standing)
    (hA : IsPreconnected M.A) (hzf : M.ZeroFreeAlongActions) (h16 : ∀ b ∈ M.A, M.Eq16At b) :
    IsNoninformative M.A M.ν M.f := by
  classical
  rcases M.A.eq_empty_or_nonempty with hAe | ⟨b₀, hb₀⟩
  · exact ⟨fun _ _ => 0, fun _ _ => 0, fun a ha => by simp [hAe] at ha⟩
  obtain ⟨D, hDA, hDc, hAD⟩ := (IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  choose! H hH using h16
  have hDae : ∀ᵐ p ∂M.ν, ∀ b ∈ D, M.fa p.1 p.2 b / M.f p.1 p.2 b = H b p.1 :=
    (ae_ball_iff hDc).mpr (fun b hb => hH b (hDA hb))
  set E : Set (ℝ × Y) := {p | (∀ b ∈ M.A, 0 < M.f p.1 p.2 b) ∧
    ∀ b ∈ D, M.fa p.1 p.2 b / M.f p.1 p.2 b = H b p.1} with hEdef
  have hE : ∀ᵐ p ∂M.ν, p ∈ E := hzf.and hDae
  refine ⟨fun x y => M.f x y b₀,
    fun x b => if h : ∃ q ∈ E, q.1 = x then
      M.f h.choose.1 h.choose.2 b / M.f h.choose.1 h.choose.2 b₀ else 0, ?_⟩
  intro b hb
  filter_upwards [hE] with p hp
  have hex : ∃ q ∈ E, q.1 = p.1 := ⟨p, hp, rfl⟩
  simp only [dif_pos hex]
  obtain ⟨hqE, hq1⟩ := hex.choose_spec
  set q := hex.choose with hqdef
  have hscore : ∀ d ∈ D, M.fa p.1 p.2 d / M.f p.1 p.2 d = M.fa q.1 q.2 d / M.f q.1 q.2 d := by
    intro d hd
    rw [hp.2 d hd, hqE.2 d hd, hq1]
  have key := aux_gen_ratio_const hM hA hDA hAD hp.1 hqE.1 hscore hb₀ hb
  have hqb₀ := hqE.1 b₀ hb₀
  field_simp
  linarith [key]

namespace AuxGenSetup

variable {M : SignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxGenSetup M s a D)
include H

-- (Internal helper, not a book item.)
lemma integrableOn_f (n : ℕ) : IntegrableOn (fun p => M.f p.1 p.2 a) (auxGenGood M s a D n) M.ν :=
  (H.std.density a H.haA).1.integrableOn

-- (Internal helper, not a book item.)
lemma integrableOn_fa (n : ℕ) :
    IntegrableOn (fun p => M.fa p.1 p.2 a) (auxGenGood M s a D n) M.ν :=
  H.reg.1.integrableOn

-- (Internal helper, not a book item.)
lemma integrableOn_mf (n : ℕ) :
    IntegrableOn (fun p => auxGenMrs M s p.1 * M.f p.1 p.2 a) (auxGenGood M s a D n) M.ν := by
  refine Integrable.bdd_mul (c := (n : ℝ) + 1) (H.std.density a H.haA).1.restrict
    H.aemeas_mrs.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hp
  rw [Real.norm_eq_abs]; exact hp.2.2.2.2.1

-- (Internal helper, not a book item.)
lemma trichotomy (hno16 : ¬ M.Eq16At a) :
    (∃ (η : ℝ × Y → ℝ) (C : ℝ) (n : ℕ), AEStronglyMeasurable η M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ (∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η p = 0) ∧
      0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν ∧ ∫ p, η p * M.fa p.1 p.2 a ∂M.ν = 0 ∧
      ∫ p, auxGenMrs M s p.1 * η p * M.f p.1 p.2 a ∂M.ν < 0) ∨
    ((∃ α : ℝ, ∀ᵐ p ∂M.ν, auxGenMrs M s p.1 = α) ∧
      ∃ (η : ℝ × Y → ℝ) (C : ℝ) (n : ℕ), AEStronglyMeasurable η M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ (∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η p = 0) ∧
      ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0 ∧ ∫ p, η p * M.fa p.1 p.2 a ∂M.ν = 1) := by
  classical
  set E := auxGenGood M s a D with hEdef
  have hE : Monotone E := H.good_mono
  set T := auxGenTest M.ν E hE with hTdef
  set ℓ₁ := auxGenEll hE (fun p => M.f p.1 p.2 a) H.integrableOn_f with hℓ₁
  set ℓ₂ := auxGenEll hE (fun p => M.fa p.1 p.2 a) H.integrableOn_fa with hℓ₂
  set ℓ₃ := auxGenEll hE (fun p => auxGenMrs M s p.1 * M.f p.1 p.2 a) H.integrableOn_mf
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
  have h16 : ∀ hbar : ℝ → ℝ, (∀ᵐ p ∂M.ν, M.fa p.1 p.2 a = hbar p.1 * M.f p.1 p.2 a) →
      M.Eq16At a := by
    intro hbar hh
    refine ⟨hbar, ?_⟩
    filter_upwards [hh, hfpos] with p hp hfp
    rw [hp, mul_div_cancel_right₀ _ hfp.ne']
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
      exact hno16 (h16 (fun _ => c) (by
        filter_upwards [hw] with p hp
        simp only [Pi.zero_apply] at hp; linarith))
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
      · exact hno16 (h16 (fun _ => c⁻¹) (by
          filter_upwards [hw] with p hp
          simp only [Pi.zero_apply] at hp
          field_simp
          linarith))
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
    have hw := hK7 (fun p => auxGenMrs M s p.1 * M.f p.1 p.2 a - α * M.f p.1 p.2 a -
        β * M.fa p.1 p.2 a)
      (fun n => ((H.integrableOn_mf n).sub ((H.integrableOn_f n).const_mul α)).sub
        ((H.integrableOn_fa n).const_mul β)) (fun η hη => by
        have h := congrArg (fun L => L ⟨η, hη⟩) hαβ
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
        change α * ∫ p, η p * M.f p.1 p.2 a ∂M.ν + β * ∫ p, η p * M.fa p.1 p.2 a ∂M.ν =
          ∫ p, η p * (auxGenMrs M s p.1 * M.f p.1 p.2 a) ∂M.ν at h
        have e : (fun p => η p * (auxGenMrs M s p.1 * M.f p.1 p.2 a - α * M.f p.1 p.2 a -
            β * M.fa p.1 p.2 a)) = fun p => η p * (auxGenMrs M s p.1 * M.f p.1 p.2 a) -
              α * (η p * M.f p.1 p.2 a) - β * (η p * M.fa p.1 p.2 a) := by
          funext p; ring
        have i1 := hint H.integrableOn_mf η hη
        have i2 := (hint H.integrableOn_f η hη).const_mul α
        have i3 := (hint H.integrableOn_fa η hη).const_mul β
        have i12 : Integrable (fun p => η p * (auxGenMrs M s p.1 * M.f p.1 p.2 a) -
            α * (η p * M.f p.1 p.2 a)) M.ν := i1.sub i2
        rw [e, integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
          ← h]
        ring)
    by_cases hβ : β = 0
    · right
      refine ⟨⟨α, ?_⟩, ?_⟩
      · filter_upwards [hw, hfpos] with p hp hfp
        simp only [Pi.zero_apply, hβ, zero_mul, sub_zero] at hp
        have : (auxGenMrs M s p.1 - α) * M.f p.1 p.2 a = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h hfp.ne'
      · obtain ⟨η, hη1, hη2⟩ := hη₁
        obtain ⟨C, n, hm, hC0, hC, hn⟩ := hunpack η
        exact ⟨η, C, n, hm, hC0, hC, hn, hη1, hη2⟩
    · exfalso
      exact hno16 (h16 (fun x => (auxGenMrs M s x - α) / β) (by
        filter_upwards [hw] with p hp
        simp only [Pi.zero_apply] at hp
        field_simp
        linarith))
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
    · have : ∫ p, auxGenMrs M s p.1 * (η' : ℝ × Y → ℝ) p * M.f p.1 p.2 a ∂M.ν = ℓ₃ η' := by
        change _ = ∫ p, (η' : ℝ × Y → ℝ) p * (auxGenMrs M s p.1 * M.f p.1 p.2 a) ∂M.ν
        congr 1; funext p; ring
      rw [this, e3]; linarith

end AuxGenSetup

end SignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] {M : SignalModel Y}

-- (Internal helper, not a book item.)
lemma aux_gen_dominates_of_informative (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) {s : ℝ → ℝ} {a : ℝ}
    (hsb : M.IsSecondBest s a) (hinterior : a ∈ interior M.A)
    (hband : M.StrictlyInsideBand s) (hG : M.PrincipalMarginalUtilityPos)
    (hA : IsPreconnected M.A) (hU : M.AgentMarginalUtilityNonneg)
    (hsep : M.AgentChoiceWellSeparated s a) (hquad : M.AgentChoiceQuadraticGrowth s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBound s a) (hreg : M.DiffUnderIntegralAt s a)
    (hzf : M.ZeroFreeAlongActions) (hinf : IsInformative M.A M.ν M.f) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxGenSetup M s a D := ⟨hM, hsb, hband, hU, hinterior, hreg, hDA, hAD, hDc⟩
  have hno16 : ¬ M.Eq16At a := fun h =>
    h21.elim (fun hall => hinf (aux_gen_noninformative_of_eq16 hM hA hzf hall))
      (fun hnone => hnone a H.haA h)
  rcases H.trichotomy hno16 with ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3⟩ |
      ⟨⟨α, hα⟩, η, C, n, hm, hC0, hC, hn, h1, h2⟩
  · exact H.dominates_of_caseA hsep hquad hm hC0 hC hn h1 h2 h3
  · exact H.dominates_of_caseC hV hG hFa hsep hquad hquadlb hα hm hC0 hC hn h1 h2

end SignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] {M : SignalModel Y}

-- (Internal helper, not a book item.)
lemma aux_gen_setIntegral_tendsto_cover {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) {E : ℕ → Set α} (hE : Monotone E)
    (hEn : ∀ n, NullMeasurableSet (E n) μ) (hcov : ∀ᵐ x ∂μ, ∃ n, x ∈ E n) :
    Tendsto (fun n => ∫ x in E n, g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have h1 : ∀ n, ∫ x in E n, g x ∂μ = ∫ x, (E n).indicator g x ∂μ := fun n =>
    (integral_indicator₀ (hEn n)).symm
  simp_rw [h1]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    (fun n => hg.aestronglyMeasurable.indicator₀ (hEn n)) hg.norm
    (fun n => Eventually.of_forall fun x => norm_indicator_le_norm_self g x) ?_
  filter_upwards [hcov] with x hx
  obtain ⟨n, hn⟩ := hx
  exact tendsto_atTop_of_eventually_const (i₀ := n) fun i hi => Set.indicator_of_mem (hE hi hn) g

-- (Internal helper, not a book item.)
lemma aux_gen_setIntegral_eventually_neg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) {E : ℕ → Set α} (hE : Monotone E)
    (hEn : ∀ n, NullMeasurableSet (E n) μ) (hcov : ∀ᵐ x ∂μ, ∃ n, x ∈ E n)
    (hneg : ∫ x, g x ∂μ < 0) : ∃ n₀, ∀ n ≥ n₀, ∫ x in E n, g x ∂μ < 0 := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((aux_gen_setIntegral_tendsto_cover hg hE hEn hcov).eventually_lt_const hneg)
  exact ⟨n₀, fun n hn => hn₀ n hn⟩

-- (Internal helper, not a book item.)
lemma aux_gen_setIntegral_eventually_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) {E : ℕ → Set α} (hE : Monotone E)
    (hEn : ∀ n, NullMeasurableSet (E n) μ) (hcov : ∀ᵐ x ∂μ, ∃ n, x ∈ E n)
    (hpos : 0 < ∫ x, g x ∂μ) : ∃ n₀, ∀ n ≥ n₀, 0 < ∫ x in E n, g x ∂μ := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((aux_gen_setIntegral_tendsto_cover hg hE hEn hcov).eventually_const_lt hpos)
  exact ⟨n₀, fun n hn => hn₀ n hn⟩

-- (Internal helper, not a book item.)
lemma aux_gen_setIntegral_unbounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hm : AEStronglyMeasurable h μ) (h0 : 0 ≤ᵐ[μ] h) (hnot : ¬ Integrable h μ)
    {E : ℕ → Set α} (hE : Monotone E) (hEn : ∀ n, NullMeasurableSet (E n) μ)
    (hcov : ∀ᵐ x ∂μ, ∃ n, x ∈ E n) (hint : ∀ n, IntegrableOn h (E n) μ) (B : ℝ) :
    ∃ n, B < ∫ x in E n, h x ∂μ := by
  have htop : ∫⁻ x, ENNReal.ofReal (h x) ∂μ = ⊤ := by
    by_contra hne
    exact hnot ((lintegral_ofReal_ne_top_iff_integrable hm h0).1 hne)
  set φ : ℕ → α → ENNReal := fun n => (E n).indicator (fun x => ENNReal.ofReal (h x)) with hφ
  have hφm : ∀ n, AEMeasurable (φ n) μ := fun n =>
    (hm.aemeasurable.ennreal_ofReal).indicator₀ (hEn n)
  have hφmono : ∀ᵐ x ∂μ, Monotone fun n => φ n x := Eventually.of_forall fun x m n hmn =>
    Set.indicator_le_indicator_of_subset (hE hmn) (fun _ => zero_le) x
  have hsup : ∀ᵐ x ∂μ, ⨆ n, φ n x = ENNReal.ofReal (h x) := by
    filter_upwards [hcov] with x hx
    obtain ⟨n, hn⟩ := hx
    apply le_antisymm
    · exact iSup_le fun m => Set.indicator_le_self (E m) _ x
    · exact le_iSup_of_le n (by simp only [hφ, Set.indicator_of_mem hn, le_refl])
  have hsupint : ⨆ n, ∫⁻ x, φ n x ∂μ = ⊤ := by
    rw [← lintegral_iSup' hφm hφmono, lintegral_congr_ae hsup, htop]
  obtain ⟨n, hn⟩ := (iSup_eq_top.1 hsupint) (ENNReal.ofReal B) ENNReal.ofReal_lt_top
  refine ⟨n, ?_⟩
  have e : ∫⁻ x, φ n x ∂μ = ENNReal.ofReal (∫ x in E n, h x ∂μ) := by
    rw [hφ, lintegral_indicator₀ (hEn n),
      ofReal_integral_eq_lintegral_ofReal (hint n) (ae_restrict_of_ae h0)]
  rw [e] at hn
  rcases le_or_gt (∫ x in E n, h x ∂μ) B with hle | hlt
  · exact absurd hn (not_lt.2 (ENNReal.ofReal_le_ofReal hle))
  · exact hlt

-- (Internal helper, not a book item.)
lemma aux_gen_slope_tendsto {φ : ℝ → ℝ} {φ' : ℝ} {A : Set ℝ} {a : ℝ}
    (hd : HasDerivWithinAt φ φ' A a) {b : ℕ → ℝ} (hbA : ∀ k, b k ∈ A) (hba : ∀ k, b k ≠ a)
    (hb : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun k => (φ (b k) - φ a) / (b k - a)) atTop (𝓝 φ') := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.1 hd
  have h2 : Tendsto b atTop (𝓝[A \ {a}] a) :=
    tendsto_nhdsWithin_iff.2 ⟨hb, Eventually.of_forall fun k => ⟨hbA k, hba k⟩⟩
  refine (h1.comp h2).congr (fun k => ?_)
  simp only [Function.comp, slope_def_field]

-- (Internal helper, not a book item.)
lemma aux_gen_exists_seq_dense {A D : Set ℝ} {a : ℝ} (hint : a ∈ interior A)
    (hAD : A ⊆ closure D) :
    ∃ b : ℕ → ℝ, (∀ k, b k ∈ D ∧ b k ≠ a) ∧ Tendsto b atTop (𝓝 a) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hsub : Ioo a (a + ε) ⊆ A := fun x hx => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hx.1])]; linarith [hx.2])
  have hcl : Ioo a (a + ε) ⊆ closure (Ioo a (a + ε) ∩ D) := fun x hx =>
    isOpen_Ioo.inter_closure ⟨hx, hAD (hsub hx)⟩
  have ha : a ∈ closure (Ioo a (a + ε) ∩ D) := by
    have h1 : closure (Ioo a (a + ε)) ⊆ closure (Ioo a (a + ε) ∩ D) :=
      closure_minimal hcl isClosed_closure
    apply h1
    rw [closure_Ioo (by linarith : a ≠ a + ε).symm.symm]
    exact ⟨le_rfl, by linarith⟩
  obtain ⟨b, hbmem, hb⟩ := mem_closure_iff_seq_limit.1 ha
  exact ⟨b, fun k => ⟨(hbmem k).2, (hbmem k).1.1.ne'⟩, hb⟩

-- (Internal helper, not a book item.)
lemma aux_gen_setIntegral_pos_of_ne {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f w : α → ℝ} (hf : Integrable f μ) (hpos : ∀ᵐ x ∂μ, 0 < f x) {B : Set α}
    (hw : ∫ x in B, w x ∂μ ≠ 0) : 0 < ∫ x in B, f x ∂μ := by
  have hμB : μ B ≠ 0 := fun h0 => hw (setIntegral_measure_zero w h0)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae (hpos.mono fun x hx => hx.le))
    hf.integrableOn]
  have : μ (Function.support f ∩ B) = μ B := by
    apply measure_congr
    filter_upwards [hpos] with x hx
    exact propext ⟨fun h => h.2, fun h => ⟨hx.ne', h⟩⟩
  rw [this]; exact pos_iff_ne_zero.2 hμB

-- (Internal helper, not a book item.)
lemma aux_gen_solve2 {p₁ p₂ q₁ q₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hq₁ : q₁ < 0)
    (hq₂ : 0 < q₂) (R₁ R₂ : ℝ) :
    ((R₁ * q₂ - p₂ * R₂) / (p₁ * q₂ - p₂ * q₁)) * p₁ +
        ((p₁ * R₂ - R₁ * q₁) / (p₁ * q₂ - p₂ * q₁)) * p₂ = R₁ ∧
      ((R₁ * q₂ - p₂ * R₂) / (p₁ * q₂ - p₂ * q₁)) * q₁ +
        ((p₁ * R₂ - R₁ * q₁) / (p₁ * q₂ - p₂ * q₁)) * q₂ = R₂ := by
  have hdet : 0 < p₁ * q₂ - p₂ * q₁ := by nlinarith
  have hne : p₁ * q₂ - p₂ * q₁ ≠ 0 := hdet.ne'
  constructor <;>
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]; ring

-- (Internal helper, not a book item.)
lemma aux_gen_solve2_bound {p₁ p₂ q₁ q₂ R₁ R₂ I₁ I₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hq₁ : q₁ < 0) (hq₂ : 0 < q₂) (hR₁ : |R₁| ≤ I₁) (hR₂ : |R₂| ≤ I₂) :
    |(R₁ * q₂ - p₂ * R₂) / (p₁ * q₂ - p₂ * q₁)| ≤ (I₁ * q₂ + p₂ * I₂) / (p₁ * q₂ - p₂ * q₁) ∧
      |(p₁ * R₂ - R₁ * q₁) / (p₁ * q₂ - p₂ * q₁)| ≤
        (p₁ * I₂ + I₁ * (-q₁)) / (p₁ * q₂ - p₂ * q₁) := by
  have hdet : 0 < p₁ * q₂ - p₂ * q₁ := by nlinarith
  have h1 : |R₁| * q₂ ≤ I₁ * q₂ := mul_le_mul_of_nonneg_right hR₁ hq₂.le
  have h2 : p₂ * |R₂| ≤ p₂ * I₂ := mul_le_mul_of_nonneg_left hR₂ hp₂.le
  have h3 : p₁ * |R₂| ≤ p₁ * I₂ := mul_le_mul_of_nonneg_left hR₂ hp₁.le
  have h4 : |R₁| * (-q₁) ≤ I₁ * (-q₁) := mul_le_mul_of_nonneg_right hR₁ (by linarith)
  constructor
  · rw [abs_div, abs_of_pos hdet]
    refine div_le_div_of_nonneg_right ?_ hdet.le
    calc |R₁ * q₂ - p₂ * R₂| ≤ |R₁ * q₂| + |p₂ * R₂| := abs_sub _ _
      _ = |R₁| * q₂ + p₂ * |R₂| := by rw [abs_mul, abs_mul, abs_of_pos hq₂, abs_of_pos hp₂]
      _ ≤ I₁ * q₂ + p₂ * I₂ := by linarith
  · rw [abs_div, abs_of_pos hdet]
    refine div_le_div_of_nonneg_right ?_ hdet.le
    calc |p₁ * R₂ - R₁ * q₁| ≤ |p₁ * R₂| + |R₁ * q₁| := abs_sub _ _
      _ = p₁ * |R₂| + |R₁| * (-q₁) := by rw [abs_mul, abs_mul, abs_of_pos hp₁, abs_of_neg hq₁]
      _ ≤ p₁ * I₂ + I₁ * (-q₁) := by linarith

-- (Internal helper, not a book item.)
lemma aux_gen_abs_add3 {a b c : ℝ} : |a + b + c| ≤ |a| + |b| + |c| :=
  abs_le.2 ⟨by linarith [neg_abs_le a, neg_abs_le b, neg_abs_le c],
    by linarith [le_abs_self a, le_abs_self b, le_abs_self c]⟩

-- (Internal helper, not a book item.)
lemma aux_gen_integrable_indicator_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : NullMeasurableSet S μ) (F : α → ℝ) :
    Integrable (S.indicator F) μ ↔ IntegrableOn F S μ := by
  have he : S =ᵐ[μ] toMeasurable μ S := hS.toMeasurable_ae_eq.symm
  rw [integrable_congr (indicator_ae_eq_of_ae_eq_set he),
    integrable_indicator_iff (measurableSet_toMeasurable μ S), IntegrableOn, IntegrableOn,
    Measure.restrict_congr_set he]

-- (Internal helper, not a book item.)
lemma aux_gen_abs_setIntegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Integrable g μ) {S : Set α} (hS : NullMeasurableSet S μ) :
    |∫ x in S, g x ∂μ| ≤ ∫ x, ‖g x‖ ∂μ := by
  rw [← integral_indicator₀ hS, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono ((aux_gen_integrable_indicator_iff hS g).2 hg.integrableOn).norm hg.norm
      fun x => norm_indicator_le_norm_self g x)

-- (Internal helper, not a book item.)
lemma aux_gen_three_indicator_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S₁ S₂ S₃ : Set α} (h₁ : NullMeasurableSet S₁ μ) (h₂ : NullMeasurableSet S₂ μ)
    (h₃ : NullMeasurableSet S₃ μ) {φ F : α → ℝ} {β γ : ℝ}
    (hφF : IntegrableOn (fun p => φ p * F p) S₁ μ) (hF₂ : IntegrableOn F S₂ μ)
    (hF₃ : IntegrableOn F S₃ μ) :
    Integrable (fun p => (S₁.indicator φ p + S₂.indicator (fun _ => β) p +
      S₃.indicator (fun _ => γ) p) * F p) μ ∧
    ∫ p, (S₁.indicator φ p + S₂.indicator (fun _ => β) p + S₃.indicator (fun _ => γ) p) * F p ∂μ
      = ∫ p in S₁, φ p * F p ∂μ + β * ∫ p in S₂, F p ∂μ + γ * ∫ p in S₃, F p ∂μ := by
  have e : (fun p => (S₁.indicator φ p + S₂.indicator (fun _ => β) p +
      S₃.indicator (fun _ => γ) p) * F p) = fun p => S₁.indicator (fun q => φ q * F q) p +
        S₂.indicator (fun q => β * F q) p + S₃.indicator (fun q => γ * F q) p := by
    funext p
    simp only [Set.indicator_mul_left]
    ring
  have i₁ : Integrable (S₁.indicator fun q => φ q * F q) μ :=
    (aux_gen_integrable_indicator_iff h₁ _).2 hφF
  have i₂ : Integrable (S₂.indicator fun q => β * F q) μ :=
    (aux_gen_integrable_indicator_iff h₂ _).2 (hF₂.const_mul β)
  have i₃ : Integrable (S₃.indicator fun q => γ * F q) μ :=
    (aux_gen_integrable_indicator_iff h₃ _).2 (hF₃.const_mul γ)
  have i₁₂ : Integrable (fun p => S₁.indicator (fun q => φ q * F q) p +
      S₂.indicator (fun q => β * F q) p) μ := i₁.add i₂
  rw [e]
  refine ⟨i₁₂.add i₃, ?_⟩
  rw [integral_add i₁₂ i₃, integral_add i₁ i₂, integral_indicator₀ h₁,
    integral_indicator₀ h₂, integral_indicator₀ h₃, integral_const_mul, integral_const_mul]

omit [MeasurableSpace Y] in
-- (Internal helper, not a book item.)
lemma aux_gen_indicator_fst {G : Set ℝ} {E : Set (ℝ × Y)} {p : ℝ × Y} (hp : p ∈ E ↔ p.1 ∈ G)
    (φ : ℝ → ℝ) : G.indicator φ p.1 = E.indicator (fun q => φ q.1) p := by
  by_cases h : p.1 ∈ G
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hp.2 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hp.1 h'))]

-- (Internal helper, not a book item.)
lemma aux_gen_eq16_of_noninformative (hM : M.Standing) (hni : IsNoninformative M.A M.ν M.f)
    {a : ℝ} (hint : a ∈ interior M.A) : M.Eq16At a := by
  obtain ⟨g, h, hgh⟩ := hni
  have ha : a ∈ M.A := interior_subset hint
  obtain ⟨D, hDA, -, hAD⟩ := (IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  obtain ⟨b, hb, hblim⟩ := aux_gen_exists_seq_dense hint hAD
  have hall : ∀ᵐ p ∂M.ν, ∀ k, M.f p.1 p.2 (b k) = g p.1 p.2 * h p.1 (b k) :=
    ae_all_iff.2 fun k => hgh (b k) (hDA (hb k).1)
  refine ⟨fun x => limUnder atTop (fun k => (h x (b k) / h x a - 1) / (b k - a)), ?_⟩
  filter_upwards [hall, hgh a ha, hM.support a ha] with p hk hpa hpos
  have hd := ((hM.derivs_wellDefined a ha).2 p.1 p.2).1
  have hlim := (aux_gen_slope_tendsto hd (fun k => hDA (hb k).1) (fun k => (hb k).2)
    hblim).div_const (M.f p.1 p.2 a)
  have hg0 : g p.1 p.2 ≠ 0 := by
    intro h0; rw [hpa, h0, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hh0 : h p.1 a ≠ 0 := by
    intro h0; rw [hpa, h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  have heq : (fun k => (M.f p.1 p.2 (b k) - M.f p.1 p.2 a) / (b k - a) / M.f p.1 p.2 a) =
      fun k => (h p.1 (b k) / h p.1 a - 1) / (b k - a) := by
    funext k
    have hbk : b k - a ≠ 0 := sub_ne_zero.2 (hb k).2
    rw [hk k, hpa]
    field_simp
  rw [heq] at hlim
  exact hlim.limUnder_eq.symm

-- (Internal helper, not a book item.)
lemma aux_gen_ratio_payoffOnly (hM : M.Standing) (hni : IsNoninformative M.A M.ν M.f) {a : ℝ}
    (ha : a ∈ M.A) {D : Set ℝ} (hDA : D ⊆ M.A) (hDc : D.Countable) :
    ∃ H : ℝ → ℝ → ℝ, ∀ᵐ p ∂M.ν, ∀ b ∈ D, M.f p.1 p.2 b = H p.1 b * M.f p.1 p.2 a := by
  obtain ⟨g, h, hgh⟩ := hni
  refine ⟨fun x b => h x b / h x a, ?_⟩
  filter_upwards [(ae_ball_iff hDc).2 (fun b hb => hgh b (hDA hb)), hgh a ha, hM.support a ha]
    with p hD hpa hpos b hb
  have hh0 : h p.1 a ≠ 0 := by
    intro h0; rw [hpa, h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  rw [hD b hb, hpa]
  field_simp

-- (Internal helper, not a book item.)
lemma aux_gen_fa_tail_signs (hM : M.Standing) (hFa' : M.FaNegSomewhere) {s : ℝ → ℝ} {a : ℝ}
    (hint : a ∈ interior M.A) (hreg : M.DiffUnderIntegralAt s a) :
    ∃ t₀ : ℝ, ∫ p in Prod.fst ⁻¹' Iic t₀, M.fa p.1 p.2 a ∂M.ν < 0 ∧
      0 < ∫ p in Prod.fst ⁻¹' Ioi t₀, M.fa p.1 p.2 a ∂M.ν := by
  obtain ⟨t₀, D₀, hD, hD0⟩ := hFa' a (interior_subset hint)
  have heq := (uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hint)).eq_deriv _
    (hreg.2.2.2.1 t₀) hD
  have hlow : ∫ p in Prod.fst ⁻¹' Iic t₀, M.fa p.1 p.2 a ∂M.ν < 0 := by rw [heq]; exact hD0
  refine ⟨t₀, hlow, ?_⟩
  have h1 := integral_add_compl
    (measurable_fst measurableSet_Iic : MeasurableSet (Prod.fst ⁻¹' Iic t₀ : Set (ℝ × Y)))
    hreg.1
  rw [aux_gen_integral_fa hM s a hint hreg] at h1
  have hc : (Prod.fst ⁻¹' Iic t₀ : Set (ℝ × Y))ᶜ = Prod.fst ⁻¹' Ioi t₀ := by ext p; simp
  rw [hc] at h1
  linarith

namespace AuxGenSetup

variable {M : SignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxGenSetup M s a D)
include H

-- (Internal helper, not a book item.)
lemma good_payoffOnly (hni : IsNoninformative M.A M.ν M.f) :
    ∃ Good' : ℕ → Set ℝ, ∀ᵐ p ∂M.ν, ∀ n, (p ∈ auxGenGood M s a D n ↔ p.1 ∈ Good' n) := by
  obtain ⟨hbar, hhbar⟩ := aux_gen_eq16_of_noninformative H.std hni H.int
  obtain ⟨Hr, hHr⟩ := aux_gen_ratio_payoffOnly H.std hni H.haA H.DA H.Dc
  refine ⟨fun n => {x | |x| ≤ (n : ℝ) + 1 ∧ M.c + ((n : ℝ) + 1)⁻¹ ≤ s x ∧
      s x + ((n : ℝ) + 1)⁻¹ ≤ M.d + x ∧
      ((n : ℝ) + 1)⁻¹ ≤ deriv M.U (s x + ((n : ℝ) + 1)⁻¹) ∧ |auxGenMrs M s x| ≤ (n : ℝ) + 1 ∧
      ∀ b ∈ D, |b - a| < ((n : ℝ) + 1)⁻¹ →
        |Hr x b - 1 - hbar x * (b - a)| ≤ ((n : ℝ) + 1) * (b - a) ^ 2}, ?_⟩
  filter_upwards [hhbar, hHr, H.std.support a H.haA] with p h16 hrat hpos n
  have hf0 : M.f p.1 p.2 a ≠ 0 := hpos.ne'
  have hfa : M.fa p.1 p.2 a = hbar p.1 * M.f p.1 p.2 a := by
    rw [← h16]; field_simp
  have key : ∀ b ∈ D, (|M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)| ≤
      ((n : ℝ) + 1) * (b - a) ^ 2 * M.f p.1 p.2 a ↔
      |Hr p.1 b - 1 - hbar p.1 * (b - a)| ≤ ((n : ℝ) + 1) * (b - a) ^ 2) := by
    intro b hb
    rw [hrat b hb, hfa]
    have e : Hr p.1 b * M.f p.1 p.2 a - M.f p.1 p.2 a - hbar p.1 * M.f p.1 p.2 a * (b - a) =
        (Hr p.1 b - 1 - hbar p.1 * (b - a)) * M.f p.1 p.2 a := by ring
    rw [e, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_iff_of_pos_right hpos
  simp only [auxGenGood, Set.mem_setOf_eq]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (forall₂_congr fun b hb => imp_congr_right fun _ => key b hb)))))

-- (Internal helper, not a book item.)
lemma mrs_gain_side (hG : M.PrincipalMarginalUtilityPos) :
    (0 ≤ᵐ[M.ν] fun p : ℝ × Y => auxGenMrs M s p.1 * (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a) ∧
    AEStronglyMeasurable
      (fun p : ℝ × Y => auxGenMrs M s p.1 * (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a) M.ν ∧
    ∀ n, IntegrableOn
      (fun p : ℝ × Y => auxGenMrs M s p.1 * (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a)
      (auxGenGood M s a D n) M.ν := by
  have hM := H.std
  refine ⟨?_, ?_, fun n => ?_⟩
  · filter_upwards [H.sb.1.1.1, H.band, hG, H.hU, hM.support a H.haA] with p hp hb hGp hUp hfp
    have hp' : s p.1 ∈ Icc M.c (M.d + p.1) := hp
    have hU'pos : 0 < deriv M.U (s p.1) := aux_deriv_U_pos hM hUp ⟨hp'.1, hb.2⟩
    have hG'pos : 0 < deriv M.G (p.1 - s p.1) := hGp (s p.1) hp'
    have hUmono : M.U M.c ≤ M.U (s p.1) :=
      (aux_strictMonoOn_U hM hUp).monotoneOn ⟨le_refl _, hp'.1.trans hp'.2⟩ hp' hp'.1
    have hm0 : 0 ≤ auxGenMrs M s p.1 := div_nonneg hG'pos.le hU'pos.le
    exact mul_nonneg (mul_nonneg hm0 (by linarith)) hfp.le
  · exact ((H.aemeas_mrs.mul (((aux_continuous_U hM).measurable.comp_aemeasurable
      H.hsm).sub_const _)).aestronglyMeasurable).mul (H.aestr_f H.haA)
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := M.c)
      (b := M.d + ((n : ℝ) + 1))).exists_bound_of_continuousOn (aux_continuous_U hM).continuousOn
    have hbd : ∀ᵐ p ∂(M.ν.restrict (auxGenGood M s a D n)),
        ‖auxGenMrs M s p.1 * (M.U (s p.1) - M.U M.c)‖ ≤ ((n : ℝ) + 1) * (C + |M.U M.c|) := by
      filter_upwards [ae_restrict_mem₀ (H.good_null n),
        ae_restrict_of_ae (H.sb.1.1.1 : ∀ᵐ p ∂M.ν, payoffOnly s p.1 p.2 ∈ Icc M.c (M.d + p.1))]
        with p hp hpI
      have hpI' : s p.1 ∈ Icc M.c (M.d + p.1) := hpI
      have hx : p.1 ≤ (n : ℝ) + 1 := (abs_le.1 hp.1).2
      have hUs : ‖M.U (s p.1)‖ ≤ C := hC _ ⟨hpI'.1, by linarith [hpI'.2]⟩
      rw [norm_mul]
      have h1 : ‖auxGenMrs M s p.1‖ ≤ (n : ℝ) + 1 := by
        rw [Real.norm_eq_abs]; exact hp.2.2.2.2.1
      have h2 : ‖M.U (s p.1) - M.U M.c‖ ≤ C + |M.U M.c| := by
        calc ‖M.U (s p.1) - M.U M.c‖ ≤ ‖M.U (s p.1)‖ + ‖M.U M.c‖ := norm_sub_le _ _
          _ ≤ C + |M.U M.c| := by rw [Real.norm_eq_abs (M.U M.c)]; linarith
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    exact Integrable.bdd_mul (H.std.density a H.haA).1.restrict
      ((H.aemeas_mrs.mul (((aux_continuous_U hM).measurable.comp_aemeasurable
        H.hsm).sub_const _)).aestronglyMeasurable.restrict) hbd

-- (Internal helper, not a book item.)
lemma mrs_gain_unbounded (hG : M.PrincipalMarginalUtilityPos)
    (hnot : ¬ Integrable (fun p : ℝ × Y =>
      auxGenMrs M s p.1 * (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a) M.ν) (B : ℝ) :
    ∃ n, B < ∫ p in auxGenGood M s a D n,
      auxGenMrs M s p.1 * (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a ∂M.ν := by
  obtain ⟨h0, hm, hint⟩ := H.mrs_gain_side hG
  exact aux_gen_setIntegral_unbounded hm h0 hnot H.good_mono H.good_null H.good_cover hint B

-- (Internal helper, not a book item.)
lemma dominates_of_caseA_witness (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a)
    {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η p = 0)
    (h1 : 0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν) (h2 : ∫ p, η p * M.fa p.1 p.2 a ∂M.ν = 0)
    (h3 : ∫ p, auxGenMrs M s p.1 * η p * M.f p.1 p.2 a ∂M.ν < 0) :
    ∃ t : ℝ, 0 < t ∧ M.StrictlyParetoDominates (auxGenPert M s η t) a s a := by
  set δ := ∫ p, η p * M.f p.1 p.2 a ∂M.ν with hδ
  set L := ∫ p, auxGenMrs M s p.1 * η p * M.f p.1 p.2 a ∂M.ν with hL
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  have hKi : 0 < K⁻¹ := inv_pos.2 hKpos
  obtain ⟨k, hk, rq, hrq, hq⟩ := hquad
  set ε0 := min (K⁻¹ / 2) rq with hε0
  have hε0pos : 0 < ε0 := lt_min (by positivity) hrq
  obtain ⟨δ0, hδ0, hsep0⟩ := hsep ε0 hε0pos
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((∀ b ∈ M.A, Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν →
        Integrable (fun p => M.G (p.1 - auxGenPert M s η t p.1 p.2) * M.f p.1 p.2 b) M.ν ∧
        |M.principalEU (auxGenPert M s η t) b - M.principalEU (payoffOnly s) b +
          t * ∫ p, auxGenMrs M s p.1 * η p * M.f p.1 p.2 b ∂M.ν| ≤ (-L / 2) * |t|) ∧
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
  set σ := auxGenPert M s η t with hσ
  have hW : ∀ b ∈ M.A, M.agentEU σ b = M.agentEU (payoffOnly s) b +
      t * ∫ p, η p * M.f p.1 p.2 b ∂M.ν := fun b hb => H.pert_agentEU hηm hC hn hwin' hb
  obtain ⟨hint, hPa⟩ := hP a H.haA H.sb.1.2.1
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
    have := neg_abs_le (M.principalEU σ a - M.principalEU (payoffOnly s) a + t * L)
    have hL0 : 0 < -L * t / 2 := by have := mul_pos (neg_pos.2 h3) ht; linarith
    nlinarith
  · rw [hW a H.haA]
    have := mul_pos ht h1
    linarith

-- (Internal helper, not a book item.)
lemma not_secondBest_of_payoffOnly_direction (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a)
    {η₀ : ℝ → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable (fun p : ℝ × Y => η₀ p.1) M.ν)
    (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η₀ p.1| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η₀ p.1 = 0)
    (h1 : 0 < ∫ p, η₀ p.1 * M.f p.1 p.2 a ∂M.ν) (h2 : ∫ p, η₀ p.1 * M.fa p.1 p.2 a ∂M.ν = 0)
    (h3 : ∫ p, auxGenMrs M s p.1 * η₀ p.1 * M.f p.1 p.2 a ∂M.ν < 0) : False := by
  obtain ⟨t, -, hdom⟩ := H.dominates_of_caseA_witness hsep hquad (η := fun p => η₀ p.1) hηm hC0
    hC hn h1 h2 h3
  rw [show auxGenPert M s (fun p => η₀ p.1) t =
      payoffOnly (fun x => auxGenUinv M (M.U (s x) + t * η₀ x)) from rfl] at hdom
  have hfeas : M.IsFeasible (payoffOnly (fun x => auxGenUinv M (M.U (s x) + t * η₀ x))) a :=
    ⟨hdom.1, hdom.2.1, H.sb.1.2.2.1.trans hdom.2.2.2.2.le, hdom.2.2.1⟩
  have := H.sb.2 _ a hfeas
  linarith [hdom.2.2.2.1]

-- (Internal helper, not a book item.)
lemma mrs_gain_integrable (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hG : M.PrincipalMarginalUtilityPos)
    (hFa' : M.FaNegSomewhere) (hni : IsNoninformative M.A M.ν M.f) :
    Integrable (fun p : ℝ × Y => auxGenMrs M s p.1 * (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a)
      M.ν := by
  by_contra hnot
  have hM := H.std
  have ha := H.haA
  obtain ⟨hw0, hwm, hwint⟩ := H.mrs_gain_side hG
  obtain ⟨Good', hG'⟩ := H.good_payoffOnly hni
  obtain ⟨t₀, hlow, hhigh⟩ := aux_gen_fa_tail_signs hM hFa' H.int H.reg
  have hmI : MeasurableSet (Prod.fst ⁻¹' Iic t₀ : Set (ℝ × Y)) := measurable_fst measurableSet_Iic
  have hmO : MeasurableSet (Prod.fst ⁻¹' Ioi t₀ : Set (ℝ × Y)) := measurable_fst measurableSet_Ioi
  have hg₁i : Integrable ((Prod.fst ⁻¹' Iic t₀ : Set (ℝ × Y)).indicator
    (fun p => M.fa p.1 p.2 a)) M.ν := H.reg.1.indicator hmI
  have hg₂i : Integrable ((Prod.fst ⁻¹' Ioi t₀ : Set (ℝ × Y)).indicator
    (fun p => M.fa p.1 p.2 a)) M.ν := H.reg.1.indicator hmO
  have hg₁int : ∫ p, (Prod.fst ⁻¹' Iic t₀ : Set (ℝ × Y)).indicator
      (fun p => M.fa p.1 p.2 a) p ∂M.ν < 0 := by
    rw [integral_indicator hmI]; exact hlow
  have hg₂int : 0 < ∫ p, (Prod.fst ⁻¹' Ioi t₀ : Set (ℝ × Y)).indicator
      (fun p => M.fa p.1 p.2 a) p ∂M.ν := by
    rw [integral_indicator hmO]; exact hhigh
  obtain ⟨n₁, hn₁⟩ := aux_gen_setIntegral_eventually_neg hg₁i H.good_mono H.good_null
    H.good_cover hg₁int
  obtain ⟨n₂, hn₂⟩ := aux_gen_setIntegral_eventually_pos hg₂i H.good_mono H.good_null
    H.good_cover hg₂int
  -- the two test sets, at the stage `n₀`
  set n₀ := max n₁ n₂ with hn₀
  set B₁ : Set (ℝ × Y) := auxGenGood M s a D n₀ ∩ Prod.fst ⁻¹' Iic t₀ with hB₁
  set B₂ : Set (ℝ × Y) := auxGenGood M s a D n₀ ∩ Prod.fst ⁻¹' Ioi t₀ with hB₂
  have hB₁n : NullMeasurableSet B₁ M.ν := (H.good_null n₀).inter hmI.nullMeasurableSet
  have hB₂n : NullMeasurableSet B₂ M.ν := (H.good_null n₀).inter hmO.nullMeasurableSet
  have hq₁ : ∫ p in B₁, M.fa p.1 p.2 a ∂M.ν < 0 := by
    have := hn₁ n₀ (le_max_left _ _)
    rwa [setIntegral_indicator hmI] at this
  have hq₂ : 0 < ∫ p in B₂, M.fa p.1 p.2 a ∂M.ν := by
    have := hn₂ n₀ (le_max_right _ _)
    rwa [setIntegral_indicator hmO] at this
  have hp₁ : 0 < ∫ p in B₁, M.f p.1 p.2 a ∂M.ν :=
    aux_gen_setIntegral_pos_of_ne (hM.density a ha).1 (hM.support a ha) hq₁.ne
  have hp₂ : 0 < ∫ p in B₂, M.f p.1 p.2 a ∂M.ν :=
    aux_gen_setIntegral_pos_of_ne (hM.density a ha).1 (hM.support a ha) hq₂.ne'
  -- the integrable weighted functions and their uniform bounds on the cover
  have hΔfi : Integrable (fun p : ℝ × Y => (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a) M.ν := by
    have := (H.sb.1.1.2 a ha).sub ((hM.density a ha).1.const_mul (M.U M.c))
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, payoffOnly]; ring
  have hΔfai : Integrable (fun p : ℝ × Y => (M.U (s p.1) - M.U M.c) * M.fa p.1 p.2 a) M.ν := by
    have := H.reg.2.1.sub (H.reg.1.const_mul (M.U M.c))
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply]; ring
  set I₁ := ∫ p, ‖(M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a‖ ∂M.ν with hI₁
  set I₂ := ∫ p, ‖(M.U (s p.1) - M.U M.c) * M.fa p.1 p.2 a‖ ∂M.ν with hI₂
  set R₁ : ℕ → ℝ := fun N => 1 + ∫ p in auxGenGood M s a D N,
    (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a ∂M.ν with hR₁
  set R₂ : ℕ → ℝ := fun N => ∫ p in auxGenGood M s a D N,
    (M.U (s p.1) - M.U M.c) * M.fa p.1 p.2 a ∂M.ν with hR₂
  have hR₁bd : ∀ N, |R₁ N| ≤ 1 + I₁ := fun N => by
    have := aux_gen_abs_setIntegral_le hΔfi (H.good_null N)
    rw [abs_le] at this ⊢
    constructor <;> simp only [hR₁] <;> linarith [this.1, this.2]
  have hR₂bd : ∀ N, |R₂ N| ≤ I₂ := fun N => aux_gen_abs_setIntegral_le hΔfai (H.good_null N)
  -- the coefficients
  set p₁ := ∫ p in B₁, M.f p.1 p.2 a ∂M.ν with hp₁def
  set p₂ := ∫ p in B₂, M.f p.1 p.2 a ∂M.ν with hp₂def
  set q₁ := ∫ p in B₁, M.fa p.1 p.2 a ∂M.ν with hq₁def
  set q₂ := ∫ p in B₂, M.fa p.1 p.2 a ∂M.ν with hq₂def
  set β : ℕ → ℝ := fun N => (R₁ N * q₂ - p₂ * R₂ N) / (p₁ * q₂ - p₂ * q₁) with hβ
  set γ : ℕ → ℝ := fun N => (p₁ * R₂ N - R₁ N * q₁) / (p₁ * q₂ - p₂ * q₁) with hγ
  have hβγ : ∀ N, β N * p₁ + γ N * p₂ = R₁ N ∧ β N * q₁ + γ N * q₂ = R₂ N := fun N =>
    aux_gen_solve2 hp₁ hp₂ hq₁ hq₂ (R₁ N) (R₂ N)
  set Bβ := ((1 + I₁) * q₂ + p₂ * I₂) / (p₁ * q₂ - p₂ * q₁) with hBβ
  set Bγ := (p₁ * I₂ + (1 + I₁) * (-q₁)) / (p₁ * q₂ - p₂ * q₁) with hBγ
  have hβbd : ∀ N, |β N| ≤ Bβ := fun N =>
    (aux_gen_solve2_bound hp₁ hp₂ hq₁ hq₂ (hR₁bd N) (hR₂bd N)).1
  have hγbd : ∀ N, |γ N| ≤ Bγ := fun N =>
    (aux_gen_solve2_bound hp₁ hp₂ hq₁ hq₂ (hR₁bd N) (hR₂bd N)).2
  set c₁ := ∫ p in B₁, auxGenMrs M s p.1 * M.f p.1 p.2 a ∂M.ν with hc₁
  set c₂ := ∫ p in B₂, auxGenMrs M s p.1 * M.f p.1 p.2 a ∂M.ν with hc₂
  -- the stage `N` at which the heavy integral dominates
  obtain ⟨N, hN⟩ := H.mrs_gain_unbounded hG hnot (Bβ * |c₁| + Bγ * |c₂|)
  set n' := max N n₀ with hn'
  -- the direction on payoff-signal pairs and its payoff-only version
  set ηE : ℝ × Y → ℝ := fun p => (auxGenGood M s a D N).indicator
    (fun q => M.U M.c - M.U (s q.1)) p + B₁.indicator (fun _ => β N) p +
    B₂.indicator (fun _ => γ N) p with hηE
  set η₀ : ℝ → ℝ := fun x => (Good' N).indicator (fun x => M.U M.c - M.U (s x)) x +
    (Good' n₀ ∩ Iic t₀).indicator (fun _ => β N) x +
    (Good' n₀ ∩ Ioi t₀).indicator (fun _ => γ N) x with hη₀
  have hηeq : ∀ᵐ p ∂M.ν, η₀ p.1 = ηE p := by
    filter_upwards [hG'] with p hp
    have h1 : p ∈ B₁ ↔ p.1 ∈ Good' n₀ ∩ Iic t₀ :=
      ⟨fun h => ⟨(hp n₀).1 h.1, h.2⟩, fun h => ⟨(hp n₀).2 h.1, h.2⟩⟩
    have h2 : p ∈ B₂ ↔ p.1 ∈ Good' n₀ ∩ Ioi t₀ :=
      ⟨fun h => ⟨(hp n₀).1 h.1, h.2⟩, fun h => ⟨(hp n₀).2 h.1, h.2⟩⟩
    simp only [hη₀, hηE]
    rw [aux_gen_indicator_fst (hp N) (fun x => M.U M.c - M.U (s x)),
      aux_gen_indicator_fst h1 (fun _ => β N), aux_gen_indicator_fst h2 (fun _ => γ N)]
  have hηEeq : ηE =ᵐ[M.ν] fun p => η₀ p.1 := hηeq.mono fun p hp => hp.symm
  -- measurability
  have hφm : AEStronglyMeasurable (fun q : ℝ × Y => M.U M.c - M.U (s q.1)) M.ν :=
    aestronglyMeasurable_const.sub
      ((aux_continuous_U hM).comp_aestronglyMeasurable H.hsm.aestronglyMeasurable)
  have hηEm : AEStronglyMeasurable ηE M.ν :=
    ((hφm.indicator₀ (H.good_null N)).add (aestronglyMeasurable_const.indicator₀ hB₁n)).add
      (aestronglyMeasurable_const.indicator₀ hB₂n)
  have hηm : AEStronglyMeasurable (fun p : ℝ × Y => η₀ p.1) M.ν := hηEm.congr hηEeq
  -- the bound
  obtain ⟨Cu, hCu⟩ := (isCompact_Icc (a := M.c)
    (b := M.d + ((N : ℝ) + 1))).exists_bound_of_continuousOn (aux_continuous_U hM).continuousOn
  set C : ℝ := |M.U M.c| + |Cu| + |β N| + |γ N| with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hC : ∀ᵐ p ∂M.ν, |η₀ p.1| ≤ C := by
    filter_upwards [hηeq, H.sb.1.1.1] with p hp hpI
    rw [hp]
    have hpI' : s p.1 ∈ Icc M.c (M.d + p.1) := hpI
    have e1 : |(auxGenGood M s a D N).indicator (fun q => M.U M.c - M.U (s q.1)) p| ≤
        |M.U M.c| + |Cu| := by
      by_cases hpE : p ∈ auxGenGood M s a D N
      · rw [Set.indicator_of_mem hpE]
        have hx : p.1 ≤ (N : ℝ) + 1 := (abs_le.1 hpE.1).2
        have hUs : ‖M.U (s p.1)‖ ≤ Cu := hCu _ ⟨hpI'.1, by linarith [hpI'.2]⟩
        rw [Real.norm_eq_abs] at hUs
        calc |M.U M.c - M.U (s p.1)| ≤ |M.U M.c| + |M.U (s p.1)| := abs_sub _ _
          _ ≤ |M.U M.c| + |Cu| := by linarith [le_abs_self Cu]
      · rw [Set.indicator_of_notMem hpE, abs_zero]; positivity
    have e2 : |B₁.indicator (fun _ => β N) p| ≤ |β N| := by
      by_cases h : p ∈ B₁
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, abs_zero]; exact abs_nonneg _
    have e3 : |B₂.indicator (fun _ => γ N) p| ≤ |γ N| := by
      by_cases h : p ∈ B₂
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, abs_zero]; exact abs_nonneg _
    calc |ηE p| ≤ |(auxGenGood M s a D N).indicator (fun q => M.U M.c - M.U (s q.1)) p| +
          |B₁.indicator (fun _ => β N) p| + |B₂.indicator (fun _ => γ N) p| := aux_gen_abs_add3
      _ ≤ C := by simp only [hCdef]; linarith
  -- vanishing off the good set at stage `n'`
  have hn : ∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n' → η₀ p.1 = 0 := by
    filter_upwards [hηeq] with p hp hpn
    rw [hp]
    have hN' : p ∉ auxGenGood M s a D N := fun h => hpn (H.good_mono (le_max_left _ _) h)
    have hn₀' : p ∉ auxGenGood M s a D n₀ := fun h => hpn (H.good_mono (le_max_right _ _) h)
    have hB₁' : p ∉ B₁ := fun h => hn₀' h.1
    have hB₂' : p ∉ B₂ := fun h => hn₀' h.1
    simp only [hηE]
    rw [Set.indicator_of_notMem hN', Set.indicator_of_notMem hB₁', Set.indicator_of_notMem hB₂']
    ring
  -- the three functionals
  have hnegΔf : Integrable (fun p : ℝ × Y => (M.U M.c - M.U (s p.1)) * M.f p.1 p.2 a) M.ν := by
    refine hΔfi.neg.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.neg_apply]; ring
  have hnegΔfa : Integrable (fun p : ℝ × Y => (M.U M.c - M.U (s p.1)) * M.fa p.1 p.2 a) M.ν := by
    refine hΔfai.neg.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.neg_apply]; ring
  have hnegw : IntegrableOn (fun p : ℝ × Y => (M.U M.c - M.U (s p.1)) *
      (auxGenMrs M s p.1 * M.f p.1 p.2 a)) (auxGenGood M s a D N) M.ν := by
    refine (hwint N).neg.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.neg_apply]; ring
  have hmfB₁ : IntegrableOn (fun p : ℝ × Y => auxGenMrs M s p.1 * M.f p.1 p.2 a) B₁ M.ν :=
    (H.integrableOn_mf n₀).mono_set Set.inter_subset_left
  have hmfB₂ : IntegrableOn (fun p : ℝ × Y => auxGenMrs M s p.1 * M.f p.1 p.2 a) B₂ M.ν :=
    (H.integrableOn_mf n₀).mono_set Set.inter_subset_left
  have hfB₁ : IntegrableOn (fun p : ℝ × Y => M.f p.1 p.2 a) B₁ M.ν :=
    (hM.density a ha).1.integrableOn
  have hfB₂ : IntegrableOn (fun p : ℝ × Y => M.f p.1 p.2 a) B₂ M.ν :=
    (hM.density a ha).1.integrableOn
  have hfaB₁ : IntegrableOn (fun p : ℝ × Y => M.fa p.1 p.2 a) B₁ M.ν := H.reg.1.integrableOn
  have hfaB₂ : IntegrableOn (fun p : ℝ × Y => M.fa p.1 p.2 a) B₂ M.ν := H.reg.1.integrableOn
  have hneg1 : ∫ p in auxGenGood M s a D N, (M.U M.c - M.U (s p.1)) * M.f p.1 p.2 a ∂M.ν =
      -∫ p in auxGenGood M s a D N, (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a ∂M.ν := by
    rw [← integral_neg]; congr 1; funext p; ring
  have hneg2 : ∫ p in auxGenGood M s a D N, (M.U M.c - M.U (s p.1)) * M.fa p.1 p.2 a ∂M.ν =
      -∫ p in auxGenGood M s a D N, (M.U (s p.1) - M.U M.c) * M.fa p.1 p.2 a ∂M.ν := by
    rw [← integral_neg]; congr 1; funext p; ring
  have hneg3 : ∫ p in auxGenGood M s a D N, (M.U M.c - M.U (s p.1)) *
      (auxGenMrs M s p.1 * M.f p.1 p.2 a) ∂M.ν =
      -∫ p in auxGenGood M s a D N,
        auxGenMrs M s p.1 * (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a ∂M.ν := by
    rw [← integral_neg]; congr 1; funext p; ring
  have h1 : 0 < ∫ p, η₀ p.1 * M.f p.1 p.2 a ∂M.ν := by
    have e := (aux_gen_three_indicator_integral (H.good_null N) hB₁n hB₂n
      (φ := fun q => M.U M.c - M.U (s q.1)) (F := fun p => M.f p.1 p.2 a) (β := β N) (γ := γ N)
      hnegΔf.integrableOn hfB₁ hfB₂).2
    have hre : (fun p : ℝ × Y => η₀ p.1 * M.f p.1 p.2 a) =ᵐ[M.ν]
        fun p => ηE p * M.f p.1 p.2 a := by
      filter_upwards [hηeq] with p hp
      rw [hp]
    rw [integral_congr_ae hre]
    simp only [hηE] at e ⊢
    rw [e, hneg1]
    have := (hβγ N).1
    simp only [hR₁] at this
    linarith
  have h2 : ∫ p, η₀ p.1 * M.fa p.1 p.2 a ∂M.ν = 0 := by
    have e := (aux_gen_three_indicator_integral (H.good_null N) hB₁n hB₂n
      (φ := fun q => M.U M.c - M.U (s q.1)) (F := fun p => M.fa p.1 p.2 a) (β := β N) (γ := γ N)
      hnegΔfa.integrableOn hfaB₁ hfaB₂).2
    have hre : (fun p : ℝ × Y => η₀ p.1 * M.fa p.1 p.2 a) =ᵐ[M.ν]
        fun p => ηE p * M.fa p.1 p.2 a := by
      filter_upwards [hηeq] with p hp
      rw [hp]
    rw [integral_congr_ae hre]
    simp only [hηE] at e ⊢
    rw [e, hneg2]
    have := (hβγ N).2
    simp only [hR₂] at this
    linarith
  have h3 : ∫ p, auxGenMrs M s p.1 * η₀ p.1 * M.f p.1 p.2 a ∂M.ν < 0 := by
    have e := (aux_gen_three_indicator_integral (H.good_null N) hB₁n hB₂n
      (φ := fun q => M.U M.c - M.U (s q.1)) (F := fun p => auxGenMrs M s p.1 * M.f p.1 p.2 a)
      (β := β N) (γ := γ N) hnegw hmfB₁ hmfB₂).2
    have hre : (fun p : ℝ × Y => auxGenMrs M s p.1 * η₀ p.1 * M.f p.1 p.2 a) =ᵐ[M.ν]
        fun p => ηE p * (auxGenMrs M s p.1 * M.f p.1 p.2 a) := by
      filter_upwards [hηeq] with p hp
      rw [hp]; ring
    rw [integral_congr_ae hre]
    simp only [hηE] at e ⊢
    rw [e, hneg3]
    have hb1 : β N * c₁ ≤ Bβ * |c₁| := by
      calc β N * c₁ ≤ |β N * c₁| := le_abs_self _
        _ = |β N| * |c₁| := abs_mul _ _
        _ ≤ Bβ * |c₁| := mul_le_mul_of_nonneg_right (hβbd N) (abs_nonneg _)
    have hb2 : γ N * c₂ ≤ Bγ * |c₂| := by
      calc γ N * c₂ ≤ |γ N * c₂| := le_abs_self _
        _ = |γ N| * |c₂| := abs_mul _ _
        _ ≤ Bγ * |c₂| := mul_le_mul_of_nonneg_right (hγbd N) (abs_nonneg _)
    linarith
  exact H.not_secondBest_of_payoffOnly_direction hsep hquad (n := n') hηm hC0 hC hn h1 h2 h3

end AuxGenSetup

end SignalModel

end Papers.Holmstrom1979
