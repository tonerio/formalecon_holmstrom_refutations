-- Modified source slice of FormalEcon 0747db1a64949b3b1d744fa76eb46898fca7d518 (Apache-2.0).
-- Selected statements below are propositions, not assumed theorems.
/-
Holmström (1979), "Moral Hazard and Observability": *Proposition 3.*, printed p. 84; *Proof:*,
printed pp. 85–86. Full reference: `papers/README.md`.
-/
import Papers.Holmstrom1979.GeneralSignalModel
import Papers.Holmstrom1979.Informativeness

open MeasureTheory Set Filter Topology TopologicalSpace

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] {M : SignalModel Y}

-- (Internal helper, not a book item.)
lemma aux_gen_sigma_algebra (hM : M.Standing) {a' : ℝ} (ha' : a' ∈ M.A) :
    ∃ 𝒢 : MeasurableSpace (ℝ × Y), 𝒢 ≤ Prod.instMeasurableSpace ∧
      Measurable[𝒢] (Prod.fst : ℝ × Y → ℝ) ∧
      (∀ b ∈ M.A, AEStronglyMeasurable[𝒢] (fun p => M.f p.1 p.2 b / M.f p.1 p.2 a') M.ν) ∧
      (IsNoninformative M.A M.ν M.f → ∀ F : ℝ × Y → ℝ, StronglyMeasurable[𝒢] F →
        ∃ κ : ℝ → ℝ, ∀ᵐ p ∂M.ν, F p = κ p.1) := by
  classical
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have hDne : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := hAD ha'
    rw [h, closure_empty] at this
    exact this
  obtain ⟨e, he⟩ := hDc.exists_eq_range hDne
  have heA : ∀ k, e k ∈ M.A := fun k => hDA (by rw [he]; exact mem_range_self k)
  set ρ : ℝ → ℝ × Y → ℝ := fun b p => M.f p.1 p.2 b / M.f p.1 p.2 a' with hρ
  have hρm : ∀ k, AEMeasurable (ρ (e k)) M.ν := fun k =>
    (hM.density (e k) (heA k)).1.aemeasurable.div (hM.density a' ha').1.aemeasurable
  set ρ' : ℕ → ℝ × Y → ℝ := fun k => (hρm k).mk with hρ'
  have hρ'm : ∀ k, Measurable (ρ' k) := fun k => (hρm k).measurable_mk
  have hρ'e : ∀ k, ρ (e k) =ᵐ[M.ν] ρ' k := fun k => (hρm k).ae_eq_mk
  set T : ℝ × Y → ℝ × (ℕ → ℝ) := fun p => (p.1, fun k => ρ' k p) with hT
  have hTm : Measurable T := measurable_fst.prodMk (measurable_pi_lambda _ hρ'm)
  refine ⟨MeasurableSpace.comap T inferInstance, hTm.comap_le, ?_, ?_, ?_⟩
  · have h1 : Measurable[MeasurableSpace.comap T inferInstance] (fun p : ℝ × Y => (T p).1) :=
      measurable_fst.comp (comap_measurable T)
    exact h1
  · intro b hb
    obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.1 (hAD hb)
    have hnu : ∀ j, ∃ k, e k = u j := fun j => by
      have := huD j; rw [he] at this; exact this
    choose nj hnj using hnu
    have hFm : ∀ j, StronglyMeasurable[MeasurableSpace.comap T inferInstance] (ρ' (nj j)) := by
      intro j
      have h1 : Measurable[MeasurableSpace.comap T inferInstance]
          (fun p : ℝ × Y => (T p).2 (nj j)) :=
        (measurable_pi_apply (nj j)).comp (measurable_snd.comp (comap_measurable T))
      exact h1.stronglyMeasurable
    refine aux_gen_aestronglyMeasurable_of_tendsto M.ν hFm ?_
    have hall : ∀ᵐ p ∂M.ν, ∀ k, ρ (e k) p = ρ' k p := ae_all_iff.2 hρ'e
    filter_upwards [hall] with p hp
    have huA : Tendsto u atTop (𝓝[M.A] b) :=
      tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall fun j => hDA (huD j)⟩
    have hcont := (((hM.derivs_wellDefined b hb).2 p.1 p.2).1.continuousWithinAt).tendsto.comp
      huA
    have h2 := hcont.div_const (M.f p.1 p.2 a')
    refine h2.congr (fun j => ?_)
    simp only [Function.comp]
    rw [← hp (nj j), hnj j]
  · rintro ⟨g, h, hgh⟩ F hF
    obtain ⟨κ₀, -, hκ₀⟩ := hF.exists_eq_measurable_comp
    refine ⟨fun x => κ₀ (x, fun k => h x (e k) / h x a'), ?_⟩
    have hall : ∀ᵐ p ∂M.ν, ∀ k, ρ (e k) p = ρ' k p := ae_all_iff.2 hρ'e
    have hfac : ∀ᵐ p ∂M.ν, ∀ k, M.f p.1 p.2 (e k) = g p.1 p.2 * h p.1 (e k) :=
      ae_all_iff.2 fun k => hgh (e k) (heA k)
    filter_upwards [hall, hfac, hgh a' ha', hM.support a' ha'] with p hp hpk hpa hpos
    rw [hκ₀]
    simp only [Function.comp, hT]
    congr 2
    funext k
    rw [← hp k]
    simp only [hρ]
    rw [hpk k, hpa]
    have hg : g p.1 p.2 ≠ 0 := by
      intro h0; rw [hpa, h0, zero_mul] at hpos; exact lt_irrefl _ hpos
    have hh : h p.1 a' ≠ 0 := by
      intro h0; rw [hpa, h0, mul_zero] at hpos; exact lt_irrefl _ hpos
    field_simp

end SignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y]

-- (Internal helper, not a book item.)
noncomputable def auxGenLaw (M : SignalModel Y) (b : ℝ) : Measure (ℝ × Y) :=
  M.ν.withDensity fun p => ENNReal.ofReal (M.f p.1 p.2 b)

variable {M : SignalModel Y}

-- (Internal helper, not a book item.)
lemma aux_gen_law_facts (hM : M.Standing) {b : ℝ} (hb : b ∈ M.A) :
    IsProbabilityMeasure (auxGenLaw M b) ∧ auxGenLaw M b ≪ M.ν ∧ M.ν ≪ auxGenLaw M b ∧
      (∀ k : ℝ × Y → ℝ, ∫ p, k p ∂(auxGenLaw M b) = ∫ p, M.f p.1 p.2 b * k p ∂M.ν) ∧
      (∀ k : ℝ × Y → ℝ, Integrable k (auxGenLaw M b) ↔
        Integrable (fun p => M.f p.1 p.2 b * k p) M.ν) := by
  have hfb := hM.density b hb
  have hf0 : 0 ≤ᵐ[M.ν] fun p => M.f p.1 p.2 b := (hM.support b hb).mono fun p hp => hp.le
  exact ⟨aux_gen_law_isProb hfb.1 hf0 hfb.2, withDensity_absolutelyContinuous _ _,
    aux_gen_law_ac_right hfb.1 (hM.support b hb), aux_gen_law_integral hfb.1 hf0,
    aux_gen_law_integrable_iff hfb.1 hf0⟩

-- (Internal helper, not a book item.)
lemma aux_gen_ce_rule (hM : M.Standing) (hU : M.AgentMarginalUtilityNonneg)
    {σ : ℝ → Y → ℝ} (hσ : M.InClass σ) {a' : ℝ} (ha' : a' ∈ M.A)
    {𝒢 : MeasurableSpace (ℝ × Y)} (h𝒢 : 𝒢 ≤ Prod.instMeasurableSpace)
    (hfst : Measurable[𝒢] (Prod.fst : ℝ × Y → ℝ))
    (hρ : ∀ b ∈ M.A, AEStronglyMeasurable[𝒢] (fun p => M.f p.1 p.2 b / M.f p.1 p.2 a') M.ν)
    (hκ : ∀ F : ℝ × Y → ℝ, StronglyMeasurable[𝒢] F → ∃ κ : ℝ → ℝ, ∀ᵐ p ∂M.ν, F p = κ p.1) :
    ∃ t : ℝ → ℝ, M.InClass (payoffOnly t) ∧
      (∀ b ∈ M.A, M.agentEU (payoffOnly t) b = M.agentEU σ b) ∧
      ∀ᵐ p ∂M.ν, M.U (t p.1) = (auxGenLaw M a')[fun q => M.U (σ q.1 q.2) | 𝒢] p ∧
        t p.1 ∈ Icc M.c (M.d + p.1) := by
  classical
  obtain ⟨hQp, hQν, hνQ, hQint, hQiff⟩ := aux_gen_law_facts hM ha'
  set Q := auxGenLaw M a' with hQ
  haveI := hQp
  haveI : IsFiniteMeasure (Q.trim h𝒢) := isFiniteMeasure_trim h𝒢
  have hUc := aux_continuous_U hM
  have hmonoJ := aux_gen_strictMonoOn_U_J hM
  set X : ℝ × Y → ℝ := fun q => M.U (σ q.1 q.2) with hX
  have hXi : Integrable X Q := (hQiff X).2 ((hσ.2 a' ha').congr
    (Eventually.of_forall fun p => by simp only [hX]; ring))
  set F := Q[X | 𝒢] with hFdef
  have hFsm : StronglyMeasurable[𝒢] F := stronglyMeasurable_condExp
  obtain ⟨κ, hκF⟩ := hκ F hFsm
  have hXb : ∀ᵐ p ∂M.ν, M.U M.c ≤ X p ∧ X p ≤ M.U (M.d + p.1) := by
    filter_upwards [hσ.1, hU] with p hp hUp
    have hm := (aux_strictMonoOn_U hM hUp).monotoneOn
    exact ⟨hm ⟨le_rfl, hp.1.trans hp.2⟩ hp hp.1, hm hp ⟨hp.1.trans hp.2, le_rfl⟩ hp.2⟩
  have hXbQ : ∀ᵐ p ∂Q, M.U M.c ≤ X p ∧ X p ≤ M.U (M.d + p.1) := hQν.ae_le hXb
  have hFlo : ∀ᵐ p ∂Q, M.U M.c ≤ F p := by
    have := condExp_mono (m := 𝒢) (integrable_const (M.U M.c)) hXi
      (hXbQ.mono fun p hp => hp.1)
    rwa [condExp_const h𝒢] at this
  have hFhi : ∀ᵐ p ∂Q, F p ≤ M.U (M.d + p.1) := by
    have hn : ∀ n : ℕ, ∀ᵐ p ∂Q, p.1 ∈ Icc (-(n : ℝ)) n → F p ≤ M.U (M.d + p.1) := by
      intro n
      have hB𝒢 : MeasurableSet[𝒢] (Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y)) :=
        hfst measurableSet_Icc
      have hBm : MeasurableSet[Prod.instMeasurableSpace]
          (Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y)) := h𝒢 _ hB𝒢
      have hVm : StronglyMeasurable[𝒢] (fun p : ℝ × Y => M.U (M.d + p.1)) :=
        (hUc.measurable.comp (measurable_const.add hfst)).stronglyMeasurable
      obtain ⟨CV, hCV⟩ := (isCompact_Icc (a := M.d - n) (b := M.d + n)).exists_bound_of_continuousOn
        hUc.continuousOn
      have hVi : Integrable ((Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y)).indicator
          (fun p : ℝ × Y => M.U (M.d + p.1))) Q := by
        refine Integrable.of_bound ((hVm.indicator hB𝒢).mono h𝒢).aestronglyMeasurable CV ?_
        filter_upwards with p
        by_cases hp : p ∈ (Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y))
        · rw [Set.indicator_of_mem hp]
          exact hCV _ ⟨by linarith [hp.1], by linarith [hp.2]⟩
        · rw [Set.indicator_of_notMem hp, norm_zero]
          exact (norm_nonneg _).trans (hCV M.d ⟨by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)],
            by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩)
      have h1 : (Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y)).indicator X ≤ᵐ[Q]
          (Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y)).indicator
            (fun p : ℝ × Y => M.U (M.d + p.1)) := by
        filter_upwards [hXbQ] with p hp
        by_cases hpB : p ∈ (Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y))
        · rw [Set.indicator_of_mem hpB, Set.indicator_of_mem hpB]; exact hp.2
        · rw [Set.indicator_of_notMem hpB, Set.indicator_of_notMem hpB]
      have h2 := condExp_mono (m := 𝒢) (hXi.indicator hBm) hVi h1
      rw [condExp_of_stronglyMeasurable h𝒢 (hVm.indicator hB𝒢) hVi] at h2
      have h3 := condExp_indicator (m := 𝒢) hXi hB𝒢
      filter_upwards [h2, h3] with p hp2 hp3 hpB
      have hpB' : p ∈ (Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y)) := hpB
      rw [hp3, Set.indicator_of_mem hpB', Set.indicator_of_mem hpB'] at hp2
      exact hp2
    rw [← ae_all_iff] at hn
    filter_upwards [hn] with p hp
    obtain ⟨n, hn'⟩ := exists_nat_ge |p.1|
    exact hp n ⟨by linarith [neg_abs_le p.1], by linarith [le_abs_self p.1]⟩
  set t : ℝ → ℝ := fun x => auxGenUinv M (κ x) with ht
  have hpt : ∀ᵐ p ∂M.ν, M.U (t p.1) = F p ∧ t p.1 ∈ Icc M.c (M.d + p.1) := by
    filter_upwards [hκF, hνQ.ae_le hFlo, hνQ.ae_le hFhi, hσ.1, hU] with p hκp hlo hhi hσp hUp
    have hcd : M.c ≤ M.d + p.1 := hσp.1.trans hσp.2
    have hsubJ : Icc M.c (M.d + p.1) ⊆ auxGenJ M := fun w hw => aux_gen_mem_J.2 ⟨hw.1, hUp w hw⟩
    obtain ⟨w, hw, hwκ⟩ := intermediate_value_Icc hcd hUc.continuousOn
      (show κ p.1 ∈ Icc (M.U M.c) (M.U (M.d + p.1)) by rw [← hκp]; exact ⟨hlo, hhi⟩)
    obtain ⟨hgJ, hgU⟩ := aux_gen_Uinv_spec (M := M) ⟨w, hsubJ hw, hwκ⟩
    have hdJ : M.d + p.1 ∈ auxGenJ M := hsubJ ⟨hcd, le_rfl⟩
    refine ⟨by rw [hgU, hκp], (aux_gen_mem_J.1 hgJ).1, ?_⟩
    rw [← hmonoJ.le_iff_le hgJ hdJ, hgU, ← hκp]
    exact hhi
  have hkey : ∀ b ∈ M.A, Integrable (fun p => M.U (t p.1) * M.f p.1 p.2 b) M.ν ∧
      ∫ p, M.U (t p.1) * M.f p.1 p.2 b ∂M.ν = ∫ p, M.U (σ p.1 p.2) * M.f p.1 p.2 b ∂M.ν := by
    intro b hb
    set ρb : ℝ × Y → ℝ := fun p => M.f p.1 p.2 b / M.f p.1 p.2 a' with hρb
    have hρQ : AEStronglyMeasurable[𝒢] ρb Q := (hρ b hb).mono_ac hQν
    have hfrac : ∀ᵐ p ∂M.ν, M.f p.1 p.2 a' * ρb p = M.f p.1 p.2 b := by
      filter_upwards [hM.support a' ha'] with p hp
      simp only [hρb]; field_simp
    have hρX : Integrable (ρb * X) Q := (hQiff _).2 ((hσ.2 b hb).congr (by
      filter_upwards [hfrac] with p hp
      simp only [Pi.mul_apply, hX]; rw [← hp]; ring))
    have hpull : Q[ρb * X | 𝒢] =ᵐ[Q] ρb * F := condExp_mul_of_aestronglyMeasurable_left hρQ hρX hXi
    have hρF : Integrable (ρb * F) Q := integrable_condExp.congr hpull
    have hpt' : (fun p => M.U (t p.1) * M.f p.1 p.2 b) =ᵐ[M.ν]
        fun p => M.f p.1 p.2 a' * (ρb * F) p := by
      filter_upwards [hpt, hfrac] with p hp hp'
      simp only [Pi.mul_apply]; rw [hp.1, ← hp']; ring
    refine ⟨((hQiff _).1 hρF).congr hpt'.symm, ?_⟩
    rw [integral_congr_ae hpt', ← hQint, ← integral_congr_ae hpull, integral_condExp h𝒢, hQint]
    refine integral_congr_ae ?_
    filter_upwards [hfrac] with p hp
    simp only [Pi.mul_apply, hX]; rw [← hp]; ring
  refine ⟨t, ⟨hpt.mono fun p hp => hp.2, fun b hb => (hkey b hb).1⟩, fun b hb => ?_,
    hpt.mono fun p hp => ⟨hp.1, hp.2⟩⟩
  rw [aux_gen_agentEU_eq hM hb (hkey b hb).1, aux_gen_agentEU_eq hM hb (hσ.2 b hb)]
  exact congrArg (· - M.V b) (hkey b hb).2

end SignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] {M : SignalModel Y}

-- (Internal helper, not a book item.)
lemma aux_gen_ce_window (hM : M.Standing) (hU : M.AgentMarginalUtilityNonneg)
    {σ : ℝ → Y → ℝ} (hσ : M.InClass σ) {a' : ℝ} (ha' : a' ∈ M.A)
    (hσG : Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') M.ν)
    {𝒢 : MeasurableSpace (ℝ × Y)} (h𝒢 : 𝒢 ≤ Prod.instMeasurableSpace)
    (hfst : Measurable[𝒢] (Prod.fst : ℝ × Y → ℝ)) (n : ℕ) :
    ∀ᵐ p ∂(auxGenLaw M a'), p.1 ∈ Icc (-(n : ℝ)) n →
      M.c ≤ (auxGenLaw M a')[(Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y)).indicator
        (fun q => σ q.1 q.2) | 𝒢] p ∧
      (auxGenLaw M a')[(Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y)).indicator
        (fun q => σ q.1 q.2) | 𝒢] p ≤ M.d + p.1 ∧
      (auxGenLaw M a')[fun q => M.U (σ q.1 q.2) | 𝒢] p ≤
        M.U ((auxGenLaw M a')[(Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y)).indicator
          (fun q => σ q.1 q.2) | 𝒢] p) ∧
      (auxGenLaw M a')[fun q => M.G (q.1 - σ q.1 q.2) | 𝒢] p ≤
        M.G (p.1 - (auxGenLaw M a')[(Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y)).indicator
          (fun q => σ q.1 q.2) | 𝒢] p) := by
  classical
  obtain ⟨hQp, hQν, -, -, hQiff⟩ := aux_gen_law_facts hM ha'
  set Q := auxGenLaw M a' with hQ
  haveI := hQp
  haveI : IsFiniteMeasure (Q.trim h𝒢) := isFiniteMeasure_trim h𝒢
  have hUc := aux_continuous_U hM
  have hGc := aux_continuous_G hM
  set B : Set (ℝ × Y) := Prod.fst ⁻¹' Icc (-(n : ℝ)) n with hB
  have hB𝒢 : MeasurableSet[𝒢] B := hfst measurableSet_Icc
  have hBm : MeasurableSet[Prod.instMeasurableSpace] B := h𝒢 _ hB𝒢
  set σ' : ℝ × Y → ℝ := fun q => σ q.1 q.2 with hσ'
  have hσm : AEMeasurable σ' Q := (aux_gen_aemeasurable_rule hM hU hσ ha').mono_ac hQν
  have hσI : ∀ᵐ q ∂Q, σ' q ∈ Icc M.c (M.d + q.1) := hQν.ae_le hσ.1
  set K : ℝ := |M.c| + |M.d| + n with hK
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hbound : ∀ {φ : ℝ × Y → ℝ}, AEStronglyMeasurable[Prod.instMeasurableSpace] φ Q → ∀ C : ℝ,
      (∀ᵐ q ∂Q, q ∈ B → ‖φ q‖ ≤ C) → Integrable (B.indicator φ) Q := by
    intro φ hφ C hC
    refine Integrable.of_bound (hφ.indicator hBm) (max C 0) ?_
    filter_upwards [hC] with q hq
    by_cases hqB : q ∈ B
    · rw [Set.indicator_of_mem hqB]; exact (hq hqB).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hqB, norm_zero]; exact le_max_right _ _
  have hσBi : Integrable (B.indicator σ') Q := by
    refine hbound hσm.aestronglyMeasurable K ?_
    filter_upwards [hσI] with q hq hqB
    have hx : |q.1| ≤ n := abs_le.2 ⟨hqB.1, hqB.2⟩
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le M.c, hq.1, abs_nonneg M.d]
    · linarith [le_abs_self M.d, hq.2, abs_nonneg M.c, le_abs_self q.1]
  have hX : Integrable (fun q => M.U (σ' q)) Q := (hQiff _).2 ((hσ.2 a' ha').congr
    (Eventually.of_forall fun p => by simp only [hσ']; ring))
  have hGσ : Integrable (fun q => M.G (q.1 - σ' q)) Q := (hQiff _).2 (hσG.congr
    (Eventually.of_forall fun p => by simp only [hσ']; ring))
  have hfstsm : StronglyMeasurable[𝒢] (fun q : ℝ × Y => q.1) := hfst.stronglyMeasurable
  have hfstm : AEStronglyMeasurable[Prod.instMeasurableSpace] (fun q : ℝ × Y => q.1) Q :=
    (measurable_fst (α := ℝ) (β := Y)).aestronglyMeasurable
  have hfstBi : Integrable (B.indicator (fun q : ℝ × Y => q.1)) Q := by
    refine hbound hfstm n ?_
    filter_upwards with q hqB
    rw [Real.norm_eq_abs]; exact abs_le.2 ⟨hqB.1, hqB.2⟩
  have hYBi : Integrable (B.indicator (fun q : ℝ × Y => q.1 - σ' q)) Q := by
    have : B.indicator (fun q : ℝ × Y => q.1 - σ' q) =
        B.indicator (fun q : ℝ × Y => q.1) - B.indicator σ' := by
      funext q; by_cases hq : q ∈ B <;> simp [hq]
    rw [this]; exact hfstBi.sub hσBi
  have hself : ∀ {φ : ℝ × Y → ℝ}, StronglyMeasurable[𝒢] φ → Integrable (B.indicator φ) Q →
      Q[B.indicator φ | 𝒢] = B.indicator φ := fun hφ hφi =>
    condExp_of_stronglyMeasurable h𝒢 (hφ.indicator hB𝒢) hφi
  have hcB : Integrable (B.indicator (fun _ : ℝ × Y => M.c)) Q :=
    (integrable_const M.c).indicator hBm
  have hdxB : Integrable (B.indicator (fun q : ℝ × Y => M.d + q.1)) Q := by
    have hdm : AEStronglyMeasurable[Prod.instMeasurableSpace] (fun q : ℝ × Y => M.d + q.1) Q :=
      ((measurable_fst (α := ℝ) (β := Y)).const_add M.d).aestronglyMeasurable
    refine hbound hdm (|M.d| + n) ?_
    filter_upwards with q hqB
    have hx : |q.1| ≤ n := abs_le.2 ⟨hqB.1, hqB.2⟩
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith)
  have hlo := condExp_mono (m := 𝒢) hcB hσBi (by
    filter_upwards [hσI] with q hq
    by_cases hqB : q ∈ B
    · rw [Set.indicator_of_mem hqB, Set.indicator_of_mem hqB]; exact hq.1
    · rw [Set.indicator_of_notMem hqB, Set.indicator_of_notMem hqB])
  rw [hself stronglyMeasurable_const hcB] at hlo
  have hhi := condExp_mono (m := 𝒢) hσBi hdxB (by
    filter_upwards [hσI] with q hq
    by_cases hqB : q ∈ B
    · rw [Set.indicator_of_mem hqB, Set.indicator_of_mem hqB]; exact hq.2
    · rw [Set.indicator_of_notMem hqB, Set.indicator_of_notMem hqB])
  have hdxsm : StronglyMeasurable[𝒢] (fun q : ℝ × Y => M.d + q.1) :=
    stronglyMeasurable_const.add hfstsm
  rw [hself hdxsm hdxB] at hhi
  have hJU := aux_gen_condExp_jensen h𝒢 hB𝒢 (aux_concaveOn_U hM) hUc hσBi (hX.indicator hBm)
  have hJG := aux_gen_condExp_jensen h𝒢 hB𝒢 (aux_concaveOn_G hM) hGc hYBi (hGσ.indicator hBm)
  have hiU := condExp_indicator (m := 𝒢) hX hB𝒢
  have hiG := condExp_indicator (m := 𝒢) hGσ hB𝒢
  have hsub : Q[B.indicator (fun q : ℝ × Y => q.1 - σ' q) | 𝒢] =ᵐ[Q]
      B.indicator (fun q : ℝ × Y => q.1) - Q[B.indicator σ' | 𝒢] := by
    have : B.indicator (fun q : ℝ × Y => q.1 - σ' q) =
        B.indicator (fun q : ℝ × Y => q.1) - B.indicator σ' := by
      funext q; by_cases hq : q ∈ B <;> simp [hq]
    rw [this]
    refine (condExp_sub hfstBi hσBi 𝒢).trans ?_
    rw [hself hfstsm hfstBi]
  filter_upwards [hlo, hhi, hJU, hJG, hiU, hiG, hsub] with p hp1 hp2 hp3 hp4 hp5 hp6 hp7 hpB
  have hpB' : p ∈ B := hpB
  rw [Set.indicator_of_mem hpB'] at hp1 hp2 hp5 hp6
  rw [hp7, Pi.sub_apply, Set.indicator_of_mem hpB'] at hp4
  rw [hp5] at hp3
  rw [hp6] at hp4
  exact ⟨hp1, hp2, hp3 hpB', hp4 hpB'⟩

end SignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] {M : SignalModel Y}

-- (Internal helper, not a book item.)
lemma aux_gen_ce_principal (hM : M.Standing) (hU : M.AgentMarginalUtilityNonneg)
    (hG : M.PrincipalMarginalUtilityPos) {σ : ℝ → Y → ℝ} (hσ : M.InClass σ) {a' : ℝ}
    (ha' : a' ∈ M.A) (hσG : Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') M.ν)
    {𝒢 : MeasurableSpace (ℝ × Y)} (h𝒢 : 𝒢 ≤ Prod.instMeasurableSpace)
    (hfst : Measurable[𝒢] (Prod.fst : ℝ × Y → ℝ)) {t : ℝ → ℝ}
    (ht : ∀ᵐ p ∂M.ν, M.U (t p.1) = (auxGenLaw M a')[fun q => M.U (σ q.1 q.2) | 𝒢] p ∧
      t p.1 ∈ Icc M.c (M.d + p.1)) :
    ∃ L : ℝ × Y → ℝ, Integrable (fun p => L p * M.f p.1 p.2 a') M.ν ∧
      (∀ᵐ p ∂M.ν, L p ≤ M.G (p.1 - t p.1)) ∧
      ∫ p, L p * M.f p.1 p.2 a' ∂M.ν = M.principalEU σ a' := by
  obtain ⟨hQp, hQν, hνQ, hQint, hQiff⟩ := aux_gen_law_facts hM ha'
  set Q := auxGenLaw M a' with hQ
  haveI := hQp
  haveI : IsFiniteMeasure (Q.trim h𝒢) := isFiniteMeasure_trim h𝒢
  set Gσ : ℝ × Y → ℝ := fun q => M.G (q.1 - σ q.1 q.2) with hGσdef
  have hGσ : Integrable Gσ Q := (hQiff _).2 (hσG.congr
    (Eventually.of_forall fun p => by simp only [hGσdef]; ring))
  refine ⟨Q[Gσ | 𝒢], ((hQiff _).1 integrable_condExp).congr
    (Eventually.of_forall fun p => by ring), ?_, ?_⟩
  · have hwin : ∀ n : ℕ, _ := fun n => aux_gen_ce_window hM hU hσ ha' hσG h𝒢 hfst n
    rw [← ae_all_iff] at hwin
    refine hνQ.ae_le ?_
    filter_upwards [hwin, hQν.ae_le ht, hQν.ae_le hU, hQν.ae_le hG] with p hp htp hUp hGp
    obtain ⟨n, hn⟩ := exists_nat_ge |p.1|
    obtain ⟨h1, h2, h3, h4⟩ := hp n ⟨by linarith [neg_abs_le p.1], by linarith [le_abs_self p.1]⟩
    set σbar := Q[(Prod.fst ⁻¹' Icc (-(n : ℝ)) n : Set (ℝ × Y)).indicator
      (fun q => σ q.1 q.2) | 𝒢] p with hσbar
    have hUm := aux_strictMonoOn_U hM hUp
    have htσ : t p.1 ≤ σbar := by
      by_contra hlt
      push Not at hlt
      have := hUm ⟨h1, h2⟩ htp.2 hlt
      rw [htp.1] at this
      linarith
    have hGm := aux_strictMonoOn_G hM (lo := -M.d) (hi := p.1 - M.c) (fun z hz => by
      have := hGp (p.1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
    have h5 : M.G (p.1 - σbar) ≤ M.G (p.1 - t p.1) :=
      hGm.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [htp.2.2], by linarith [htp.2.1]⟩
        (by linarith)
    exact h4.trans h5
  · have e1 : ∫ p, (Q[Gσ | 𝒢]) p * M.f p.1 p.2 a' ∂M.ν = ∫ p, (Q[Gσ | 𝒢]) p ∂Q := by
      rw [hQint]; congr 1; funext p; ring
    rw [e1, integral_condExp h𝒢, hQint]
    unfold SignalModel.principalEU
    congr 1; funext p; simp only [hGσdef]; ring

-- (Internal helper, not a book item.)
lemma aux_gen_G_rule_bounds (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos) {t : ℝ → ℝ}
    (ht : M.InClass (payoffOnly t)) :
    ∀ᵐ p ∂M.ν, M.G (-M.d) ≤ M.G (p.1 - t p.1) ∧ M.G (p.1 - t p.1) ≤ M.G (p.1 - M.c) := by
  filter_upwards [ht.1, hG] with p hp hGp
  have hp' : t p.1 ∈ Icc M.c (M.d + p.1) := hp
  have hGm := aux_strictMonoOn_G hM (lo := -M.d) (hi := p.1 - M.c) (fun z hz => by
    have := hGp (p.1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
    simpa using this)
  have h1 : M.G (-M.d) ≤ M.G (p.1 - t p.1) :=
    hGm.monotoneOn ⟨le_refl _, by linarith [hp'.1, hp'.2]⟩
      ⟨by linarith [hp'.1, hp'.2], by linarith [hp'.1, hp'.2]⟩ (by linarith [hp'.2])
  have h2 : M.G (p.1 - t p.1) ≤ M.G (p.1 - M.c) :=
    hGm.monotoneOn ⟨by linarith [hp'.1, hp'.2], by linarith [hp'.1, hp'.2]⟩
      ⟨by linarith [hp'.1, hp'.2], le_refl _⟩ (by linarith [hp'.1])
  exact ⟨h1, h2⟩

-- (Internal helper, not a book item.)
lemma aux_gen_G_rule_aesm (hM : M.Standing) (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ}
    (ht : M.InClass (payoffOnly t)) {a' : ℝ} (ha' : a' ∈ M.A) :
    AEStronglyMeasurable (fun p : ℝ × Y => M.G (p.1 - t p.1) * M.f p.1 p.2 a') M.ν := by
  have h1 : AEMeasurable (fun p : ℝ × Y => t p.1) M.ν :=
    aux_gen_aemeasurable_rule hM hU (σ := payoffOnly t) ht ha'
  have h2 : AEMeasurable (fun p : ℝ × Y => p.1 - t p.1) M.ν :=
    (measurable_fst.aemeasurable).sub h1
  have h3 : AEStronglyMeasurable (fun p : ℝ × Y => M.G (p.1 - t p.1)) M.ν :=
    (aux_continuous_G hM).comp_aestronglyMeasurable h2.aestronglyMeasurable
  exact h3.mul (hM.density a' ha').1.aestronglyMeasurable

-- (Internal helper, not a book item.)
lemma aux_gen_G_rule_integrable_of_top (hM : M.Standing) (hU : M.AgentMarginalUtilityNonneg)
    (hG : M.PrincipalMarginalUtilityPos) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {a' : ℝ} (ha' : a' ∈ M.A)
    (htop : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a') M.ν) :
    Integrable (fun p : ℝ × Y => M.G (p.1 - t p.1) * M.f p.1 p.2 a') M.ν := by
  have hb := aux_gen_G_rule_bounds hM hG ht
  refine integrable_of_le_of_le (aux_gen_G_rule_aesm hM hU ht ha') ?_ ?_
    ((hM.density a' ha').1.const_mul (M.G (-M.d))) htop
  · filter_upwards [hb, hM.support a' ha'] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp.1 hfp.le
  · filter_upwards [hb, hM.support a' ha'] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp.2 hfp.le

omit [MeasurableSpace Y] in
-- (Internal helper, not a book item.)
lemma aux_gen_mvt_lower {U : ℝ → ℝ} {c u₀ w : ℝ} (hU : Differentiable ℝ U)
    (hu₀ : ∀ w, c ≤ w → u₀ ≤ deriv U w) (hw : c ≤ w) : u₀ * (w - c) ≤ U w - U c :=
  Convex.mul_sub_le_image_sub_of_le_deriv (convex_Ici c) hU.continuous.continuousOn
    hU.differentiableOn (fun x hx => hu₀ x (by rw [interior_Ici] at hx; exact le_of_lt hx))
    c Set.self_mem_Ici w hw hw

omit [MeasurableSpace Y] in
-- (Internal helper, not a book item.)
lemma aux_gen_antitone_of_hasDerivWithinAt_nonpos {F : ℝ → ℝ} {A : Set ℝ}
    (hFa : ∀ β ∈ A, ∃ D, HasDerivWithinAt F D A β ∧ D ≤ 0)
    {a' b : ℝ} (hab : Icc a' b ⊆ A) (hle : a' ≤ b) : F b ≤ F a' := by
  choose! D hD using hFa
  have hcont : ContinuousOn F (Icc a' b) := fun x hx =>
    ((hD x (hab hx)).1.continuousWithinAt).mono hab
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a' b) (f' := D) hcont
    (fun x hx => ((hD x (hab (interior_subset hx))).1).mono (interior_subset.trans hab))
    (fun x hx => (hD x (hab (interior_subset hx))).2)
  exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

-- (Internal helper, not a book item.)
lemma aux_gen_heavy_transfer {α : Type*} [MeasurableSpace α] {ν : Measure α} {F₁ F₂ h : α → ℝ}
    (hF₁ : Integrable F₁ ν) (hF₁0 : 0 ≤ᵐ[ν] F₁) (hF₂ : Integrable F₂ ν) (hF₂0 : 0 ≤ᵐ[ν] F₂)
    (hh : AEMeasurable h ν) (hh0 : 0 ≤ᵐ[ν] h)
    (hlev : ∀ t : ℝ, ν.withDensity (fun p => ENNReal.ofReal (F₁ p)) {a | t < h a} ≤
      ν.withDensity (fun p => ENNReal.ofReal (F₂ p)) {a | t < h a})
    (hnot : ¬ Integrable (fun p => F₁ p * h p) ν) :
    ¬ Integrable (fun p => F₂ p * h p) ν := by
  intro hint2
  apply hnot
  have hQ₁ : ν.withDensity (fun p => ENNReal.ofReal (F₁ p)) ≪ ν :=
    withDensity_absolutelyContinuous _ _
  have hQ₂ : ν.withDensity (fun p => ENNReal.ofReal (F₂ p)) ≪ ν :=
    withDensity_absolutelyContinuous _ _
  have h2 : Integrable h (ν.withDensity fun p => ENNReal.ofReal (F₂ p)) :=
    (aux_gen_law_integrable_iff hF₂ hF₂0 h).2 hint2
  have hlc : ∀ Q : Measure α, Q ≪ ν →
      ∫⁻ p, ENNReal.ofReal (h p) ∂Q = ∫⁻ t in Ioi 0, Q {a | t < h a} :=
    fun Q hQ => lintegral_eq_lintegral_meas_lt Q (hQ.ae_le hh0) (hh.mono_ac hQ)
  have hfin2 : ∫⁻ p, ENNReal.ofReal (h p) ∂(ν.withDensity fun p => ENNReal.ofReal (F₂ p)) ≠ ⊤ :=
    h2.lintegral_lt_top.ne
  have hle : ∫⁻ p, ENNReal.ofReal (h p) ∂(ν.withDensity fun p => ENNReal.ofReal (F₁ p)) ≤
      ∫⁻ p, ENNReal.ofReal (h p) ∂(ν.withDensity fun p => ENNReal.ofReal (F₂ p)) := by
    rw [hlc _ hQ₁, hlc _ hQ₂]
    exact lintegral_mono fun t => hlev t
  have h1 : Integrable h (ν.withDensity fun p => ENNReal.ofReal (F₁ p)) :=
    (lintegral_ofReal_ne_top_iff_integrable (hh.mono_ac hQ₁).aestronglyMeasurable
      (hQ₁.ae_le hh0)).1 (ne_top_of_le_ne_top hfin2 hle)
  exact (aux_gen_law_integrable_iff hF₁ hF₁0 h).1 h1

-- (Internal helper, not a book item.)
lemma aux_gen_law_le_of_setIntegral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F₁ F₂ : α → ℝ} (hF₁ : Integrable F₁ ν) (hF₁0 : 0 ≤ᵐ[ν] F₁) (hF₂ : Integrable F₂ ν)
    (hF₂0 : 0 ≤ᵐ[ν] F₂) {S : Set α} (hS : MeasurableSet S)
    (hle : 0 ≤ ∫ p in S, (F₂ p - F₁ p) ∂ν) :
    ν.withDensity (fun p => ENNReal.ofReal (F₁ p)) S ≤
      ν.withDensity (fun p => ENNReal.ofReal (F₂ p)) S := by
  rw [withDensity_apply _ hS, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hF₁.integrableOn (ae_restrict_of_ae hF₁0),
    ← ofReal_integral_eq_lintegral_ofReal hF₂.integrableOn (ae_restrict_of_ae hF₂0)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_sub hF₂.integrableOn hF₁.integrableOn] at hle
  linarith

-- (Internal helper, not a book item.)
lemma aux_gen_G_c_integrable_of_marginal_utility_bddBelow (hM : M.Standing)
    (hG : M.PrincipalMarginalUtilityPos) {σ : ℝ → Y → ℝ} (hσ : M.InClass σ) {a' : ℝ}
    (ha' : a' ∈ M.A) (hσG : Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') M.ν)
    {u₀ : ℝ} (hu₀pos : 0 < u₀) (hu₀ : ∀ w, M.c ≤ w → u₀ ≤ deriv M.U w) :
    Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a') M.ν := by
  set K : ℝ := deriv M.G (-M.d) / u₀ with hK
  have hm : AEStronglyMeasurable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a') M.ν :=
    ((aux_continuous_G hM).comp_aestronglyMeasurable
      ((measurable_fst.sub_const M.c).aestronglyMeasurable)).mul
      (hM.density a' ha').1.aestronglyMeasurable
  have hup : Integrable (fun p => (M.G (p.1 - σ p.1 p.2) +
      K * (M.U (σ p.1 p.2) - M.U M.c)) * M.f p.1 p.2 a') M.ν := by
    have := hσG.add (((hσ.2 a' ha').sub ((hM.density a' ha').1.const_mul (M.U M.c))).const_mul K)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hpt : ∀ᵐ p ∂M.ν, M.G (-M.d) ≤ M.G (p.1 - M.c) ∧
      M.G (p.1 - M.c) ≤ M.G (p.1 - σ p.1 p.2) + K * (M.U (σ p.1 p.2) - M.U M.c) := by
    filter_upwards [hσ.1, hG] with p hp hGp
    have hcd : M.c ≤ M.d + p.1 := hp.1.trans hp.2
    have hGm := aux_strictMonoOn_G hM (lo := -M.d) (hi := p.1 - M.c) (fun z hz => by
      have := hGp (p.1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
    have h1 : M.G (-M.d) ≤ M.G (p.1 - M.c) :=
      hGm.monotoneOn ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
    have hG'd : 0 < deriv M.G (-M.d) := by
      have := hGp (M.d + p.1) ⟨hcd, le_refl _⟩
      simpa using this
    have htan := aux_gen_tangent_le (aux_concaveOn_G hM) hM.principal_concave.1
      (p.1 - σ p.1 p.2) (p.1 - M.c)
    have hanti : deriv M.G (p.1 - σ p.1 p.2) ≤ deriv M.G (-M.d) :=
      aux_antitone_deriv_G hM (show -M.d ≤ p.1 - σ p.1 p.2 by linarith [hp.2])
    have hmvt := aux_gen_mvt_lower hM.agent_riskAverse.1 hu₀ hp.1
    have h2 : deriv M.G (p.1 - σ p.1 p.2) * (p.1 - M.c - (p.1 - σ p.1 p.2)) ≤
        K * (M.U (σ p.1 p.2) - M.U M.c) := by
      have e : p.1 - M.c - (p.1 - σ p.1 p.2) = σ p.1 p.2 - M.c := by ring
      rw [e]
      have hσc : 0 ≤ σ p.1 p.2 - M.c := by linarith [hp.1]
      calc deriv M.G (p.1 - σ p.1 p.2) * (σ p.1 p.2 - M.c)
          ≤ deriv M.G (-M.d) * (σ p.1 p.2 - M.c) := mul_le_mul_of_nonneg_right hanti hσc
        _ = K * (u₀ * (σ p.1 p.2 - M.c)) := by rw [hK]; field_simp
        _ ≤ K * (M.U (σ p.1 p.2) - M.U M.c) :=
            mul_le_mul_of_nonneg_left hmvt (div_nonneg hG'd.le hu₀pos.le)
    exact ⟨h1, by linarith⟩
  refine integrable_of_le_of_le hm ?_ ?_ ((hM.density a' ha').1.const_mul (M.G (-M.d))) hup
  · filter_upwards [hpt, hM.support a' ha'] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp.1 hfp.le
  · filter_upwards [hpt, hM.support a' ha'] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp.2 hfp.le

-- (Internal helper, not a book item.)
lemma aux_gen_payoffDist_antitone (hFa : M.FaNonpos) (hA : IsPreconnected M.A) {a' b : ℝ}
    (ha' : a' ∈ M.A) (hb : b ∈ M.A) (hle : a' ≤ b) (t : ℝ) :
    M.payoffDist t b ≤ M.payoffDist t a' :=
  aux_gen_antitone_of_hasDerivWithinAt_nonpos (F := fun b' => M.payoffDist t b')
    (fun β hβ => hFa β hβ t) (hA.Icc_subset ha' hb) hle

-- (Internal helper, not a book item.)
lemma aux_gen_fosd_upperLevel_at_actions (hM : M.Standing) {a' b : ℝ} (ha' : a' ∈ M.A)
    (hb : b ∈ M.A) (hFb : ∀ t, M.payoffDist t b ≤ M.payoffDist t a') {S : Set ℝ}
    (hS : ∀ᵐ p ∂M.ν, p.1 ∈ S) {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ S) (t : ℝ) :
    0 ≤ ∫ p in {p : ℝ × Y | t < ψ p.1}, (M.f p.1 p.2 b - M.f p.1 p.2 a') ∂M.ν := by
  have hg : Integrable (fun p : ℝ × Y => M.f p.1 p.2 b - M.f p.1 p.2 a') M.ν :=
    (hM.density b hb).1.sub (hM.density a' ha').1
  have hg0 : ∫ p, (M.f p.1 p.2 b - M.f p.1 p.2 a') ∂M.ν = 0 := by
    rw [integral_sub (hM.density b hb).1 (hM.density a' ha').1, (hM.density b hb).2,
      (hM.density a' ha').2, sub_self]
  have hlow : ∀ t, ∫ p in Prod.fst ⁻¹' Iic t, (M.f p.1 p.2 b - M.f p.1 p.2 a') ∂M.ν ≤ 0 := by
    intro t
    rw [integral_sub (hM.density b hb).1.integrableOn (hM.density a' ha').1.integrableOn]
    have := hFb t
    unfold SignalModel.payoffDist at this
    linarith
  exact aux_gen_fosd_upperLevel_nonneg_on hg hg0 hlow hS hψ t

-- (Internal helper, not a book item.)
lemma aux_gen_heavy_transfers_up (hM : M.Standing) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hcd : ∀ᵐ p ∂M.ν, M.c ≤ M.d + p.1)
    {a' b : ℝ} (ha' : a' ∈ M.A) (hb : b ∈ M.A) (hle : a' ≤ b)
    (htop : ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a') M.ν) :
    ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 b) M.ν := by
  set S : Set ℝ := {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - u)}
    with hSdef
  have hS : ∀ᵐ p ∂M.ν, p.1 ∈ S := by
    filter_upwards [hcd, hG] with p h1 h2 using ⟨h1, h2⟩
  set ψ : ℝ → ℝ := fun x => M.G (x - M.c) - M.G (-M.d) with hψdef
  have hGle : ∀ {x x' : ℝ}, x ∈ S → x' ∈ S → x ≤ x' → M.G (x - M.c) ≤ M.G (x' - M.c) := by
    intro x x' hx hx' hxx'
    have hGm := aux_strictMonoOn_G hM (lo := -M.d) (hi := x' - M.c) (fun z hz => by
      have := hx'.2 (x' - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
    exact hGm.monotoneOn ⟨by linarith [hx.1], by linarith⟩ ⟨by linarith [hx'.1], le_refl _⟩
      (by linarith)
  have hψmono : MonotoneOn ψ S := fun x hx x' hx' hxx' => by
    simp only [hψdef]; linarith [hGle hx hx' hxx']
  have hψ0 : ∀ x ∈ S, 0 ≤ ψ x := fun x hx => by
    have hGm := aux_strictMonoOn_G hM (lo := -M.d) (hi := x - M.c) (fun z hz => by
      have := hx.2 (x - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
    have := hGm.monotoneOn ⟨le_refl _, by linarith [hx.1]⟩ ⟨by linarith [hx.1], le_refl _⟩
      (by linarith [hx.1])
    simp only [hψdef]; linarith
  have hψc : Continuous ψ :=
    ((aux_continuous_G hM).comp (continuous_id.sub continuous_const)).sub continuous_const
  have hhm : Measurable (fun p : ℝ × Y => ψ p.1) := hψc.measurable.comp measurable_fst
  have hh0 : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => ψ p.1 := by
    filter_upwards [hS] with p hp using hψ0 _ hp
  have hf0 : ∀ {β : ℝ}, β ∈ M.A → 0 ≤ᵐ[M.ν] fun p : ℝ × Y => M.f p.1 p.2 β := fun hβ =>
    (hM.support _ hβ).mono fun p hp => hp.le
  have hFb := aux_gen_payoffDist_antitone hFa hA ha' hb hle
  have hlev : ∀ t : ℝ,
      M.ν.withDensity (fun p => ENNReal.ofReal (M.f p.1 p.2 a')) {p | t < ψ p.1} ≤
      M.ν.withDensity (fun p => ENNReal.ofReal (M.f p.1 p.2 b)) {p | t < ψ p.1} := fun t =>
    aux_gen_law_le_of_setIntegral (hM.density a' ha').1 (hf0 ha') (hM.density b hb).1 (hf0 hb)
      (measurableSet_lt measurable_const hhm)
      (aux_gen_fosd_upperLevel_at_actions hM ha' hb hFb hS hψmono t)
  have hnot : ¬ Integrable (fun p : ℝ × Y => M.f p.1 p.2 a' * ψ p.1) M.ν := by
    intro hi
    apply htop
    refine (hi.add ((hM.density a' ha').1.const_mul (M.G (-M.d)))).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, hψdef]; ring
  have hres := aux_gen_heavy_transfer (hM.density a' ha').1 (hf0 ha') (hM.density b hb).1
    (hf0 hb) hhm.aemeasurable hh0 hlev hnot
  intro hi
  apply hres
  refine (hi.sub ((hM.density b hb).1.const_mul (M.G (-M.d)))).congr
    (Eventually.of_forall fun p => ?_)
  simp only [Pi.sub_apply, hψdef]; ring

-- (Internal helper, not a book item.)
lemma aux_gen_G_c_integrable_at_secondBest (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {s : ℝ → ℝ} {a : ℝ} (hsb : M.IsSecondBest s a)
    (hband : M.StrictlyInsideBand s)
    (hmU : Integrable (fun p : ℝ × Y => deriv M.G (p.1 - s p.1) / deriv M.U (s p.1) *
      (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a) M.ν) :
    Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a) M.ν := by
  have ha : a ∈ M.A := hsb.1.2.2.2.1
  have hm : AEStronglyMeasurable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a) M.ν :=
    ((aux_continuous_G hM).comp_aestronglyMeasurable
      ((measurable_fst.sub_const M.c).aestronglyMeasurable)).mul
      (hM.density a ha).1.aestronglyMeasurable
  have hup : Integrable (fun p : ℝ × Y => (M.G (p.1 - s p.1) +
      deriv M.G (p.1 - s p.1) / deriv M.U (s p.1) * (M.U (s p.1) - M.U M.c)) *
        M.f p.1 p.2 a) M.ν := by
    refine (hsb.1.2.1.add hmU).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, payoffOnly]; ring
  have hpt : ∀ᵐ p ∂M.ν, M.G (-M.d) ≤ M.G (p.1 - M.c) ∧ M.G (p.1 - M.c) ≤
      M.G (p.1 - s p.1) + deriv M.G (p.1 - s p.1) / deriv M.U (s p.1) *
        (M.U (s p.1) - M.U M.c) := by
    filter_upwards [hsb.1.1.1, hband, hG, hU] with p hp hb hGp hUp
    have hp' : s p.1 ∈ Icc M.c (M.d + p.1) := hp
    have hGm := aux_strictMonoOn_G hM (lo := -M.d) (hi := p.1 - M.c) (fun z hz => by
      have := hGp (p.1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
    have h1 : M.G (-M.d) ≤ M.G (p.1 - M.c) :=
      hGm.monotoneOn ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
    have hU'pos : 0 < deriv M.U (s p.1) := aux_deriv_U_pos hM hUp ⟨hp'.1, hb.2⟩
    have hG'pos : 0 < deriv M.G (p.1 - s p.1) := hGp (s p.1) hp'
    have htG := aux_gen_tangent_le (aux_concaveOn_G hM) hM.principal_concave.1
      (p.1 - s p.1) (p.1 - M.c)
    have htU := aux_gen_tangent_le (aux_concaveOn_U hM) hM.agent_riskAverse.1 (s p.1) M.c
    have hsc : s p.1 - M.c ≤ (M.U (s p.1) - M.U M.c) / deriv M.U (s p.1) := by
      rw [le_div_iff₀ hU'pos]; nlinarith
    have h2 : deriv M.G (p.1 - s p.1) * (s p.1 - M.c) ≤
        deriv M.G (p.1 - s p.1) / deriv M.U (s p.1) * (M.U (s p.1) - M.U M.c) := by
      calc deriv M.G (p.1 - s p.1) * (s p.1 - M.c)
          ≤ deriv M.G (p.1 - s p.1) * ((M.U (s p.1) - M.U M.c) / deriv M.U (s p.1)) :=
            mul_le_mul_of_nonneg_left hsc hG'pos.le
        _ = _ := by ring
    have e : p.1 - M.c - (p.1 - s p.1) = s p.1 - M.c := by ring
    rw [e] at htG
    exact ⟨h1, by linarith⟩
  refine integrable_of_le_of_le hm ?_ ?_ ((hM.density a ha).1.const_mul (M.G (-M.d))) hup
  · filter_upwards [hpt, hM.support a ha] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp.1 hfp.le
  · filter_upwards [hpt, hM.support a ha] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp.2 hfp.le

-- (Internal helper, not a book item.)
lemma aux_gen_secondBest_lt_of_heavy (hM : M.Standing) (hFa : M.FaNonpos)
    (hA : IsPreconnected M.A) (hG : M.PrincipalMarginalUtilityPos)
    (hcd : ∀ᵐ p ∂M.ν, M.c ≤ M.d + p.1) {a a' : ℝ} (ha : a ∈ M.A) (ha' : a' ∈ M.A)
    (hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a) M.ν)
    (htop : ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a') M.ν) : a < a' := by
  by_contra h
  exact aux_gen_heavy_transfers_up hM hFa hA hG hcd ha' ha (not_lt.1 h) htop hlight

omit [MeasurableSpace Y] in
-- (Internal helper, not a book item.)
lemma aux_gen_tendsto_integral_moving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {f : X → ℝ} {φ : ℕ → X → ℝ} {ψ : X → ℝ} {C : ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hf : Integrable f μ)
    (hF0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ F n x) (hint : ∀ n, ∫ x, F n x ∂μ = ∫ x, f x ∂μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hφ : ∀ n, AEStronglyMeasurable (φ n) μ) (hφb : ∀ n, ∀ᵐ x ∂μ, |φ n x| ≤ C)
    (hφlim : ∀ᵐ x ∂μ, Tendsto (fun n => φ n x) atTop (𝓝 (ψ x))) :
    Tendsto (fun n => ∫ x, φ n x * F n x ∂μ) atTop (𝓝 (∫ x, ψ x * f x ∂μ)) := by
  have hφF : ∀ n, Integrable (fun x => φ n x * F n x) μ := fun n =>
    (hF n).bdd_mul (hφ n) (c := C) (by simpa [Real.norm_eq_abs] using hφb n)
  have hφf : ∀ n, Integrable (fun x => φ n x * f x) μ := fun n =>
    hf.bdd_mul (hφ n) (c := C) (by simpa [Real.norm_eq_abs] using hφb n)
  have h2 : Tendsto (fun n => ∫ x, φ n x * f x ∂μ) atTop
      (𝓝 (∫ x, ψ x * f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * |f x|)
      (fun n => (hφf n).aestronglyMeasurable) (hf.abs.const_mul C) ?_ ?_
    · intro n
      filter_upwards [hφb n] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    · filter_upwards [hφlim] with x hx
      exact hx.mul tendsto_const_nhds
  have hS := aux_gen_scheffe (l := atTop) (Eventually.of_forall hF) hf (Eventually.of_forall hF0)
    (Eventually.of_forall hint) hlim
  have h1 : Tendsto (fun n => ∫ x, φ n x * (F n x - f x) ∂μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hC : Tendsto (fun n => C * ∫ x, |F n x - f x| ∂μ) atTop (𝓝 0) := by
      simpa using hS.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
      (Eventually.of_forall fun n => ?_) hC
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
    · exact Eventually.of_forall fun x => norm_nonneg _
    · exact ((hF n).sub hf).abs.const_mul C
    · filter_upwards [hφb n] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  have hi : Integrable (fun x => φ n x * (F n x - f x)) μ :=
    ((hφF n).sub (hφf n)).congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  rw [← integral_add hi (hφf n)]
  congr 1
  ext x
  ring

omit [MeasurableSpace Y] in
-- (Internal helper, not a book item.)
lemma aux_gen_exists_truncation_level {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k F : X → ℝ} (hk : AEStronglyMeasurable k μ) (hk0 : 0 ≤ᵐ[μ] k) (hF : Integrable F μ)
    (hF0 : 0 ≤ᵐ[μ] F) (hnot : ¬ Integrable (fun x => k x * F x) μ) (B : ℝ) :
    ∃ L : ℕ, B < ∫ x, min (k x) L * F x ∂μ := by
  have hkF0 : 0 ≤ᵐ[μ] fun x => k x * F x := by
    filter_upwards [hk0, hF0] with x h1 h2
    exact mul_nonneg h1 h2
  have htop : ∫⁻ x, ENNReal.ofReal (k x * F x) ∂μ = ⊤ := by
    by_contra h
    exact hnot ((lintegral_ofReal_ne_top_iff_integrable (hk.mul hF.aestronglyMeasurable) hkF0).1 h)
  have hmin_int : ∀ n : ℕ, Integrable (fun x => min (k x) n * F x) μ := fun n =>
    hF.bdd_mul ((hk.aemeasurable.min aemeasurable_const).aestronglyMeasurable) (c := n) (by
      filter_upwards [hk0] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx (Nat.cast_nonneg n))]
      exact min_le_right _ _)
  have hmin0 : ∀ n : ℕ, 0 ≤ᵐ[μ] fun x => min (k x) n * F x := fun n => by
    filter_upwards [hk0, hF0] with x h1 h2
    exact mul_nonneg (le_min h1 (Nat.cast_nonneg n)) h2
  have hmono : Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (min (k x) n * F x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (k x * F x) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hmin_int n).aemeasurable.ennreal_ofReal) ?_ ?_
    · filter_upwards [hk0, hF0] with x h1 h2
      intro m n hmn
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.2 hmn)) h2
    · filter_upwards [hk0] with x h1
      obtain ⟨N, hN⟩ := exists_nat_ge (k x)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      rw [min_eq_left (hN.trans (Nat.cast_le.2 hn))]
  rw [htop] at hmono
  have hev := (tendsto_order.1 hmono).1 (ENNReal.ofReal B) ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨n, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hmin_int n) (hmin0 n)] at hn
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 hn).1

-- (Internal helper, not a book item.)
lemma aux_gen_uniform_upper_tail (hM : M.Standing) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    {β : ℝ} (hβ : β ∈ M.A) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ b ∈ M.A, b ≤ β →
      ∫ p in Prod.fst ⁻¹' Ioi (n : ℝ), M.f p.1 p.2 b ∂M.ν ≤ η := by
  have hfβ := (hM.density β hβ).1
  have hmono : Monotone (fun n : ℕ => (Prod.fst ⁻¹' Iic (n : ℝ) : Set (ℝ × Y))) :=
    fun m n hmn => preimage_mono (Iic_subset_Iic.2 (Nat.cast_le.2 hmn))
  have hunion : (⋃ n : ℕ, (Prod.fst ⁻¹' Iic (n : ℝ) : Set (ℝ × Y))) = univ :=
    iUnion_eq_univ_iff.2 fun p => (exists_nat_ge p.1).imp fun _ h => h
  have hT := tendsto_setIntegral_of_monotone (f := fun p : ℝ × Y => M.f p.1 p.2 β) (μ := M.ν)
    (fun n : ℕ => measurable_fst (measurableSet_Iic (a := (n : ℝ)))) hmono
    (by rw [hunion]; exact hfβ.integrableOn)
  rw [hunion, setIntegral_univ, (hM.density β hβ).2] at hT
  have hev := hT.eventually_const_lt (show (1 : ℝ) - η < 1 by linarith)
  filter_upwards [hev] with n hn b hb hbβ
  have hFb := aux_gen_payoffDist_antitone hFa hA hb hβ hbβ (n : ℝ)
  have hcompl : ∫ p in Prod.fst ⁻¹' Ioi (n : ℝ), M.f p.1 p.2 b ∂M.ν =
      1 - M.payoffDist n b := by
    have := integral_add_compl (μ := M.ν) (f := fun p : ℝ × Y => M.f p.1 p.2 b)
      (measurable_fst (measurableSet_Iic (a := (n : ℝ)))) (hM.density b hb).1
    rw [(hM.density b hb).2] at this
    have e : (Prod.fst ⁻¹' Iic (n : ℝ) : Set (ℝ × Y))ᶜ =
        Prod.fst ⁻¹' Ioi (n : ℝ) := by
      rw [← preimage_compl, compl_Iic]
    rw [e] at this
    unfold SignalModel.payoffDist
    linarith
  rw [hcompl]
  unfold SignalModel.payoffDist at hFb ⊢
  linarith

section Steer

variable (M)

-- (Internal helper, not a book item.)
noncomputable def auxGenBonus (t : ℝ → ℝ) (ε L x : ℝ) : ℝ :=
  if ε * L ≤ M.U (M.d + x) - M.U (t x) then min (M.G (x - t x) - M.G (-M.d)) L else 0

-- (Internal helper, not a book item.)
noncomputable def auxGenSteerPsi (t : ℝ → ℝ) (ε K L x : ℝ) : ℝ :=
  if x ≤ K then auxGenBonus M t ε L x else 0

-- (Internal helper, not a book item.)
noncomputable def auxGenSteer (t : ℝ → ℝ) (ε K L x : ℝ) : ℝ :=
  if x ≤ K then auxGenUinv M (M.U (t x) + ε * auxGenBonus M t ε L x) else M.d + x

variable {M}

-- (Internal helper, not a book item.)
lemma aux_gen_steer_pointwise (hM : M.Standing) {t : ℝ → ℝ} {ε K L x : ℝ} (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (htx : t x ∈ Icc M.c (M.d + x))
    (hUx : ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u)
    (hGx : ∀ u ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - u)) :
    0 ≤ auxGenBonus M t ε L x ∧ auxGenBonus M t ε L x ≤ L ∧
    ε * auxGenBonus M t ε L x ≤ M.U (M.d + x) - M.U (t x) ∧
    M.U (t x) + ε * auxGenBonus M t ε L x ∈ M.U '' auxGenJ M ∧
    auxGenSteer M t ε K L x ∈ Icc (t x) (M.d + x) ∧
    M.U (auxGenSteer M t ε K L x) =
      (if x ≤ K then M.U (t x) + ε * auxGenBonus M t ε L x else M.U (M.d + x)) ∧
    M.U M.c ≤ M.U (t x) ∧ M.U (t x) ≤ M.U (auxGenSteer M t ε K L x) ∧
    M.U (auxGenSteer M t ε K L x) ≤ M.U (M.d + x) ∧
    0 ≤ M.G (x - t x) - M.G (-M.d) ∧ 0 ≤ M.G (x - auxGenSteer M t ε K L x) - M.G (-M.d) := by
  have hcd : M.c ≤ M.d + x := htx.1.trans htx.2
  have hUm : StrictMonoOn M.U (Icc M.c (M.d + x)) := aux_strictMonoOn_U hM hUx
  have hUmono := hUm.monotoneOn
  have hGm : StrictMonoOn M.G (Icc (-M.d) (x - M.c)) :=
    aux_strictMonoOn_G hM (lo := -M.d) (hi := x - M.c) (fun z hz => by
      have := hGx (x - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
  have hk0 : 0 ≤ M.G (x - t x) - M.G (-M.d) := by
    have : M.G (-M.d) ≤ M.G (x - t x) :=
      hGm.monotoneOn ⟨le_refl _, by linarith [htx.1, htx.2]⟩
        ⟨by linarith [htx.2], by linarith [htx.1]⟩ (by linarith [htx.2])
    linarith
  have hroom : 0 ≤ M.U (M.d + x) - M.U (t x) := by
    have : M.U (t x) ≤ M.U (M.d + x) := hUmono htx ⟨hcd, le_refl _⟩ htx.2
    linarith
  have hb0 : 0 ≤ auxGenBonus M t ε L x := by
    unfold auxGenBonus; split_ifs
    · exact le_min hk0 hL
    · exact le_refl _
  have hbL : auxGenBonus M t ε L x ≤ L := by
    unfold auxGenBonus; split_ifs
    · exact min_le_right _ _
    · exact hL
  have hbroom : ε * auxGenBonus M t ε L x ≤ M.U (M.d + x) - M.U (t x) := by
    unfold auxGenBonus; split_ifs with h
    · calc ε * min (M.G (x - t x) - M.G (-M.d)) L ≤ ε * L :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hε
        _ ≤ _ := h
    · simpa using hroom
  have hκ1 : M.U (t x) ≤ M.U (t x) + ε * auxGenBonus M t ε L x := by
    have := mul_nonneg hε hb0; linarith
  have hκ2 : M.U (t x) + ε * auxGenBonus M t ε L x ≤ M.U (M.d + x) := by linarith
  have hJ : Icc (t x) (M.d + x) ⊆ auxGenJ M := fun w hw =>
    aux_gen_mem_J.2 ⟨htx.1.trans hw.1, hUx w ⟨htx.1.trans hw.1, hw.2⟩⟩
  have hκJ : M.U (t x) + ε * auxGenBonus M t ε L x ∈ M.U '' auxGenJ M :=
    image_mono hJ (intermediate_value_Icc htx.2 (aux_continuous_U hM).continuousOn ⟨hκ1, hκ2⟩)
  obtain ⟨hinvJ, hinvU⟩ := aux_gen_Uinv_spec hκJ
  have hUJ := aux_gen_strictMonoOn_U_J hM
  have htJ : t x ∈ auxGenJ M := hJ ⟨le_refl _, htx.2⟩
  have hdJ : M.d + x ∈ auxGenJ M := hJ ⟨htx.2, le_refl _⟩
  have hlo : t x ≤ auxGenUinv M (M.U (t x) + ε * auxGenBonus M t ε L x) :=
    (hUJ.le_iff_le htJ hinvJ).1 (by rw [hinvU]; exact hκ1)
  have hhi : auxGenUinv M (M.U (t x) + ε * auxGenBonus M t ε L x) ≤ M.d + x :=
    (hUJ.le_iff_le hinvJ hdJ).1 (by rw [hinvU]; exact hκ2)
  have hr : auxGenSteer M t ε K L x ∈ Icc (t x) (M.d + x) := by
    unfold auxGenSteer; split_ifs
    · exact ⟨hlo, hhi⟩
    · exact ⟨htx.2, le_refl _⟩
  have hUr : M.U (auxGenSteer M t ε K L x) =
      (if x ≤ K then M.U (t x) + ε * auxGenBonus M t ε L x else M.U (M.d + x)) := by
    unfold auxGenSteer; split_ifs
    · exact hinvU
    · rfl
  have hUc : M.U M.c ≤ M.U (t x) := hUmono ⟨le_refl _, hcd⟩ htx htx.1
  have hUtr : M.U (t x) ≤ M.U (auxGenSteer M t ε K L x) := by
    rw [hUr]; split_ifs
    · exact hκ1
    · exact hUmono htx ⟨hcd, le_refl _⟩ htx.2
  have hUrd : M.U (auxGenSteer M t ε K L x) ≤ M.U (M.d + x) := by
    rw [hUr]; split_ifs
    · exact hκ2
    · exact le_refl _
  have hkr : 0 ≤ M.G (x - auxGenSteer M t ε K L x) - M.G (-M.d) := by
    have : M.G (-M.d) ≤ M.G (x - auxGenSteer M t ε K L x) :=
      hGm.monotoneOn ⟨le_refl _, by linarith [htx.1, htx.2]⟩
        ⟨by linarith [hr.2], by linarith [hr.1, htx.1]⟩ (by linarith [hr.2])
    linarith
  exact ⟨hb0, hbL, hbroom, hκJ, hr, hUr, hUc, hUtr, hUrd, hk0, hkr⟩

-- (Internal helper, not a book item.)
lemma aux_gen_steer_ae (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    ∀ᵐ p ∂M.ν, 0 ≤ auxGenBonus M t ε L p.1 ∧ auxGenBonus M t ε L p.1 ≤ L ∧
    ε * auxGenBonus M t ε L p.1 ≤ M.U (M.d + p.1) - M.U (t p.1) ∧
    M.U (t p.1) + ε * auxGenBonus M t ε L p.1 ∈ M.U '' auxGenJ M ∧
    auxGenSteer M t ε K L p.1 ∈ Icc (t p.1) (M.d + p.1) ∧
    M.U (auxGenSteer M t ε K L p.1) =
      (if p.1 ≤ K then M.U (t p.1) + ε * auxGenBonus M t ε L p.1 else M.U (M.d + p.1)) ∧
    M.U M.c ≤ M.U (t p.1) ∧ M.U (t p.1) ≤ M.U (auxGenSteer M t ε K L p.1) ∧
    M.U (auxGenSteer M t ε K L p.1) ≤ M.U (M.d + p.1) ∧
    0 ≤ M.G (p.1 - t p.1) - M.G (-M.d) ∧
    0 ≤ M.G (p.1 - auxGenSteer M t ε K L p.1) - M.G (-M.d) := by
  filter_upwards [ht.1, hU, hG] with p h1 h2 h3
  exact aux_gen_steer_pointwise hM hε hL h1 h2 h3

-- (Internal helper, not a book item.)
lemma aux_gen_steer_aemeasurable (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    AEMeasurable (fun p : ℝ × Y => auxGenSteer M t ε K L p.1) M.ν ∧
    AEMeasurable (fun p : ℝ × Y => auxGenSteerPsi M t ε K L p.1) M.ν := by
  have hUc := aux_continuous_U hM
  have hGc := aux_continuous_G hM
  have hbon : Measurable (fun q : ℝ × ℝ => if ε * L ≤ M.U (M.d + q.1) - M.U q.2 then
      min (M.G (q.1 - q.2) - M.G (-M.d)) L else 0) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le measurable_const
        (((hUc.comp (continuous_const.add continuous_fst)).measurable).sub
          (hUc.comp continuous_snd).measurable)
    · exact ((hGc.comp (continuous_fst.sub continuous_snd)).measurable.sub
        measurable_const).min measurable_const
  have hΦ : Measurable (fun q : ℝ × ℝ => M.U q.2 +
      ε * (if ε * L ≤ M.U (M.d + q.1) - M.U q.2 then
        min (M.G (q.1 - q.2) - M.G (-M.d)) L else 0)) :=
    ((hUc.comp continuous_snd).measurable).add (hbon.const_mul ε)
  have ht' := aux_gen_aemeasurable_rule hM hU (σ := payoffOnly t) ht hb
  have hκ : AEMeasurable (fun p : ℝ × Y => M.U (t p.1) + ε * auxGenBonus M t ε L p.1) M.ν :=
    hΦ.comp_aemeasurable (measurable_fst.aemeasurable.prodMk ht')
  have hmem : ∀ᵐ p ∂M.ν,
      M.U (t p.1) + ε * auxGenBonus M t ε L p.1 ∈ M.U '' auxGenJ M := by
    filter_upwards [aux_gen_steer_ae hM hG hU ht (K := K) hε hL] with p hp
    exact hp.2.2.2.1
  have hinv := aux_gen_aemeasurable_Uinv_comp hM hκ hmem
  have hΨ : Measurable (fun q : ℝ × ℝ => if q.1 ≤ K then q.2 else M.d + q.1) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_snd
      (measurable_const.add measurable_fst)
  have hΞ : Measurable (fun q : ℝ × ℝ => if q.1 ≤ K then
      (if ε * L ≤ M.U (M.d + q.1) - M.U q.2 then min (M.G (q.1 - q.2) - M.G (-M.d)) L else 0)
      else 0) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const) hbon measurable_const
  exact ⟨hΨ.comp_aemeasurable (measurable_fst.aemeasurable.prodMk hinv),
    hΞ.comp_aemeasurable (measurable_fst.aemeasurable.prodMk ht')⟩

-- (Internal helper, not a book item.)
lemma aux_gen_steer_G_integrable (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    Integrable
      (fun p : ℝ × Y => M.G (p.1 - auxGenSteer M t ε K L p.1) * M.f p.1 p.2 b) M.ν := by
  obtain ⟨hr, -⟩ := aux_gen_steer_aemeasurable hM hG hU ht hb hε hL
  have hae := aux_gen_steer_ae hM hG hU ht (K := K) hε hL
  have hGm : AEStronglyMeasurable
      (fun p : ℝ × Y => M.G (p.1 - auxGenSteer M t ε K L p.1)) M.ν :=
    (aux_continuous_G hM).comp_aestronglyMeasurable
      (measurable_fst.aemeasurable.sub hr).aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-M.d) (max (K - M.c) (-M.d))) (aux_continuous_G hM).continuousOn
  refine (hM.density b hb).1.bdd_mul hGm (c := C) ?_
  filter_upwards [hae, ht.1] with p hp ht1
  have ht1' : t p.1 ∈ Icc M.c (M.d + p.1) := ht1
  obtain ⟨-, -, -, -, h5, -⟩ := hp
  apply hC
  refine ⟨by linarith [h5.2], ?_⟩
  by_cases hxK : p.1 ≤ K
  · have : p.1 - auxGenSteer M t ε K L p.1 ≤ K - M.c := by linarith [h5.1, ht1'.1]
    exact this.trans (le_max_left _ _)
  · have : auxGenSteer M t ε K L p.1 = M.d + p.1 := by unfold auxGenSteer; rw [if_neg hxK]
    rw [this]
    have e : p.1 - (M.d + p.1) = -M.d := by ring
    rw [e]
    exact le_max_right _ _

-- (Internal helper, not a book item.)
lemma aux_gen_steer_principal_ge (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    M.G (-M.d) + ∫ p, min (M.G (p.1 - auxGenSteer M t ε K L p.1) - M.G (-M.d)) L *
        M.f p.1 p.2 b ∂M.ν ≤
      M.principalEU (payoffOnly (auxGenSteer M t ε K L)) b := by
  have hGi := aux_gen_steer_G_integrable hM hG hU ht hb (K := K) hε hL
  have hae := aux_gen_steer_ae hM hG hU ht (K := K) hε hL
  obtain ⟨hr, -⟩ := aux_gen_steer_aemeasurable hM hG hU ht hb (K := K) hε hL
  have hfb := (hM.density b hb).1
  have hGm : AEStronglyMeasurable
      (fun p : ℝ × Y => M.G (p.1 - auxGenSteer M t ε K L p.1)) M.ν :=
    (aux_continuous_G hM).comp_aestronglyMeasurable
      (measurable_fst.aemeasurable.sub hr).aestronglyMeasurable
  have hκm : AEStronglyMeasurable
      (fun p : ℝ × Y => min (M.G (p.1 - auxGenSteer M t ε K L p.1) - M.G (-M.d)) L) M.ν :=
    ((hGm.aemeasurable.sub aemeasurable_const).min aemeasurable_const).aestronglyMeasurable
  have hκi : Integrable
      (fun p : ℝ × Y => min (M.G (p.1 - auxGenSteer M t ε K L p.1) - M.G (-M.d)) L *
        M.f p.1 p.2 b) M.ν := by
    refine hfb.bdd_mul hκm (c := L) ?_
    filter_upwards [hae] with p hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hp
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min h11 hL)]
    exact min_le_right _ _
  have hsum : Integrable (fun p : ℝ × Y =>
      (M.G (-M.d) + min (M.G (p.1 - auxGenSteer M t ε K L p.1) - M.G (-M.d)) L) *
        M.f p.1 p.2 b) M.ν :=
    ((hfb.const_mul (M.G (-M.d))).add hκi).congr
      (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
  have e : ∫ p, (M.G (-M.d) + min (M.G (p.1 - auxGenSteer M t ε K L p.1) - M.G (-M.d)) L) *
      M.f p.1 p.2 b ∂M.ν = M.G (-M.d) + ∫ p, min (M.G (p.1 - auxGenSteer M t ε K L p.1) -
        M.G (-M.d)) L * M.f p.1 p.2 b ∂M.ν := by
    simp_rw [add_mul]
    rw [integral_add (hfb.const_mul _) hκi, integral_const_mul, (hM.density b hb).2, mul_one]
  rw [← e]
  unfold SignalModel.principalEU
  simp only [payoffOnly]
  refine integral_mono_ae hsum hGi ?_
  filter_upwards [hM.support b hb] with p hfp
  refine mul_le_mul_of_nonneg_right ?_ hfp.le
  linarith [min_le_left (M.G (p.1 - auxGenSteer M t ε K L p.1) - M.G (-M.d)) L]

-- (Internal helper, not a book item.)
lemma aux_gen_steer_tendsto (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {ε K : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hε0 : ∀ n, 0 ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0))
    (hK : ∀ x : ℝ, ∀ᶠ n in atTop, x ≤ K n) :
    ∀ᵐ p ∂M.ν,
      Tendsto (fun n => auxGenSteerPsi M t (ε n) (K n) L p.1) atTop
        (𝓝 (min (M.G (p.1 - t p.1) - M.G (-M.d)) L)) ∧
      Tendsto (fun n => min (M.G (p.1 - auxGenSteer M t (ε n) (K n) L p.1) - M.G (-M.d)) L)
        atTop (𝓝 (min (M.G (p.1 - t p.1) - M.G (-M.d)) L)) := by
  filter_upwards [ht.1, hU, hG] with p ht1₀ hUp hGp
  have ht1 : t p.1 ∈ Icc M.c (M.d + p.1) := ht1₀
  have hpt := fun n => aux_gen_steer_pointwise hM (K := K n) (hε0 n) hL ht1 hUp hGp
  have hcd : M.c ≤ M.d + p.1 := ht1.1.trans ht1.2
  have hUm : StrictMonoOn M.U (Icc M.c (M.d + p.1)) := aux_strictMonoOn_U hM hUp
  have hroom0 : 0 ≤ M.U (M.d + p.1) - M.U (t p.1) :=
    le_trans (mul_nonneg (hε0 0) (hpt 0).1) (hpt 0).2.2.1
  have hεL : Tendsto (fun n => ε n * L) atTop (𝓝 0) := by simpa using hε.mul_const L
  have hpsi : ∀ᶠ n in atTop, auxGenSteerPsi M t (ε n) (K n) L p.1 =
      min (M.G (p.1 - t p.1) - M.G (-M.d)) L := by
    rcases hroom0.lt_or_eq with hpos | hzero
    · filter_upwards [hK p.1, hεL.eventually_lt_const hpos] with n hn hlt
      unfold auxGenSteerPsi auxGenBonus
      rw [if_pos hn, if_pos hlt.le]
    · have htd : t p.1 = M.d + p.1 := hUm.injOn ht1 ⟨hcd, le_refl _⟩ (by linarith)
      have hk0 : M.G (p.1 - t p.1) - M.G (-M.d) = 0 := by
        rw [htd]
        have e : p.1 - (M.d + p.1) = -M.d := by ring
        rw [e, sub_self]
      have hmin : min (M.G (p.1 - t p.1) - M.G (-M.d)) L = 0 := by
        rw [hk0]; exact min_eq_left hL
      filter_upwards [hK p.1] with n hn
      unfold auxGenSteerPsi auxGenBonus
      rw [if_pos hn]
      split_ifs <;> rw [hmin]
  refine ⟨tendsto_const_nhds.congr' (hpsi.mono fun n hn => hn.symm), ?_⟩
  have hr : Tendsto (fun n => auxGenSteer M t (ε n) (K n) L p.1) atTop (𝓝 (t p.1)) := by
    refine tendsto_order.2 ⟨fun a' ha' => Eventually.of_forall fun n => ?_, fun a' ha' => ?_⟩
    · exact lt_of_lt_of_le ha' (hpt n).2.2.2.2.1.1
    · by_cases hda : M.d + p.1 < a'
      · exact Eventually.of_forall fun n => lt_of_le_of_lt (hpt n).2.2.2.2.1.2 hda
      · have ha'I : a' ∈ Icc M.c (M.d + p.1) := ⟨ht1.1.trans ha'.le, not_lt.1 hda⟩
        have hUa : M.U (t p.1) < M.U a' := hUm ht1 ha'I ha'
        filter_upwards [hK p.1, hεL.eventually_lt_const (sub_pos.2 hUa)] with n hn hlt
        by_contra hcon
        have hle : a' ≤ auxGenSteer M t (ε n) (K n) L p.1 := not_lt.1 hcon
        have hrI : auxGenSteer M t (ε n) (K n) L p.1 ∈ Icc M.c (M.d + p.1) :=
          ⟨ht1.1.trans (hpt n).2.2.2.2.1.1, (hpt n).2.2.2.2.1.2⟩
        have h1 : M.U a' ≤ M.U (auxGenSteer M t (ε n) (K n) L p.1) := hUm.monotoneOn ha'I hrI hle
        have h2 := (hpt n).2.2.2.2.2.1
        rw [if_pos hn] at h2
        have h3 : ε n * auxGenBonus M t (ε n) L p.1 ≤ ε n * L :=
          mul_le_mul_of_nonneg_left (hpt n).2.1 (hε0 n)
        linarith
  have hGr : Tendsto (fun n => M.G (p.1 - auxGenSteer M t (ε n) (K n) L p.1)) atTop
      (𝓝 (M.G (p.1 - t p.1))) :=
    ((aux_continuous_G hM).tendsto _).comp (tendsto_const_nhds.sub hr)
  exact (hGr.sub_const _).min tendsto_const_nhds

end Steer

omit [MeasurableSpace Y] in
-- (Internal helper, not a book item.)
lemma aux_gen_scheffe' {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → X → ℝ} {f : X → ℝ}
    (hF : ∀ᶠ i in l, Integrable (F i) μ) (hf : Integrable f μ)
    (hF0 : ∀ᶠ i in l, ∀ᵐ x ∂μ, 0 ≤ F i x)
    (hint : Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ)))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, |F i x - f x| ∂μ) l (𝓝 0) := by
  have hP : Tendsto (fun i => ∫ x, max (f x - F i x) 0 ∂μ) l (𝓝 (∫ x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |f x|) ?_ ?_ hf.abs ?_
    · filter_upwards [hF] with i hi
      exact ((hf.sub hi).aestronglyMeasurable.sup aestronglyMeasurable_const)
    · filter_upwards [hF0] with i hi
      filter_upwards [hi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self (f x)]) (abs_nonneg _)
    · filter_upwards [hlim] with x hx
      have : Tendsto (fun i => f x - F i x) l (𝓝 (f x - f x)) := tendsto_const_nhds.sub hx
      have h2 := this.max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using h2
  rw [integral_zero] at hP
  have hEq : ∀ᶠ i in l, ∫ x, |F i x - f x| ∂μ =
      ((∫ x, F i x ∂μ) - ∫ x, f x ∂μ) + 2 * ∫ x, max (f x - F i x) 0 ∂μ := by
    filter_upwards [hF] with i hi
    have hpt : ∀ x, |F i x - f x| = (F i x - f x) + 2 * max (f x - F i x) 0 := by
      intro x
      rcases le_total (F i x) (f x) with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    have hi2 : Integrable (fun x => max (f x - F i x) 0) μ := (hf.sub hi).pos_part
    simp_rw [hpt]
    have hadd := integral_add (μ := μ) (f := fun x => F i x - f x)
      (g := fun x => 2 * max (f x - F i x) 0) (hi.sub hf) (hi2.const_mul 2)
    rw [hadd, integral_sub hi hf, integral_const_mul]
  have hT : Tendsto (fun i => ((∫ x, F i x ∂μ) - ∫ x, f x ∂μ) +
      2 * ∫ x, max (f x - F i x) 0 ∂μ) l (𝓝 0) := by
    have h1 := hint.sub_const (∫ x, f x ∂μ)
    rw [sub_self] at h1
    have h2 := hP.const_mul 2
    rw [mul_zero] at h2
    simpa using h1.add h2
  exact hT.congr' (hEq.mono fun i hi => hi.symm)

-- (Internal helper, not a book item.)
lemma aux_gen_fosd_transfer_le (hM : M.Standing) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    {b β : ℝ} (hb : b ∈ M.A) (hβ : β ∈ M.A) (hle : b ≤ β) {S : Set ℝ}
    (hS : ∀ᵐ p ∂M.ν, p.1 ∈ S) {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψ : MonotoneOn ψ S)
    (hψ0 : ∀ x ∈ S, 0 ≤ ψ x) (hint : Integrable (fun p : ℝ × Y => ψ p.1 * M.f p.1 p.2 β) M.ν) :
    Integrable (fun p : ℝ × Y => ψ p.1 * M.f p.1 p.2 b) M.ν ∧
      ∫ p, ψ p.1 * M.f p.1 p.2 b ∂M.ν ≤ ∫ p, ψ p.1 * M.f p.1 p.2 β ∂M.ν := by
  have hfb := (hM.density b hb).1
  have hfβ := (hM.density β hβ).1
  have hf0b : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => M.f p.1 p.2 b :=
    (hM.support b hb).mono fun p hp => hp.le
  have hf0β : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => M.f p.1 p.2 β :=
    (hM.support β hβ).mono fun p hp => hp.le
  have hhm : Measurable (fun p : ℝ × Y => ψ p.1) := hψm.comp measurable_fst
  have hh0 : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => ψ p.1 := by
    filter_upwards [hS] with p hp using hψ0 _ hp
  have hFb : ∀ t, M.payoffDist t β ≤ M.payoffDist t b := fun t =>
    aux_gen_payoffDist_antitone hFa hA hb hβ hle t
  have hlev : ∀ t : ℝ, M.ν.withDensity (fun p => ENNReal.ofReal (M.f p.1 p.2 b)) {p | t < ψ p.1} ≤
      M.ν.withDensity (fun p => ENNReal.ofReal (M.f p.1 p.2 β)) {p | t < ψ p.1} := fun t =>
    aux_gen_law_le_of_setIntegral hfb hf0b hfβ hf0β (measurableSet_lt measurable_const hhm)
      (aux_gen_fosd_upperLevel_at_actions hM hb hβ hFb hS hψ t)
  have hQb : M.ν.withDensity (fun p => ENNReal.ofReal (M.f p.1 p.2 b)) ≪ M.ν :=
    withDensity_absolutelyContinuous _ _
  have hQβ : M.ν.withDensity (fun p => ENNReal.ofReal (M.f p.1 p.2 β)) ≪ M.ν :=
    withDensity_absolutelyContinuous _ _
  have hintβ : Integrable (fun p : ℝ × Y => ψ p.1)
      (M.ν.withDensity fun p => ENNReal.ofReal (M.f p.1 p.2 β)) :=
    (aux_gen_law_integrable_iff hfβ hf0β _).2
      (hint.congr (Eventually.of_forall fun p => mul_comm _ _))
  have hlc : ∀ Q : Measure (ℝ × Y), Q ≪ M.ν →
      ∫⁻ p, ENNReal.ofReal (ψ p.1) ∂Q = ∫⁻ t in Ioi 0, Q {p | t < ψ p.1} :=
    fun Q hQ => lintegral_eq_lintegral_meas_lt Q (hQ.ae_le hh0) (hhm.aemeasurable.mono_ac hQ)
  have hle' : ∫⁻ p, ENNReal.ofReal (ψ p.1)
        ∂(M.ν.withDensity fun p => ENNReal.ofReal (M.f p.1 p.2 b)) ≤
      ∫⁻ p, ENNReal.ofReal (ψ p.1)
        ∂(M.ν.withDensity fun p => ENNReal.ofReal (M.f p.1 p.2 β)) := by
    rw [hlc _ hQb, hlc _ hQβ]
    exact lintegral_mono fun t => hlev t
  have hfinβ : ∫⁻ p, ENNReal.ofReal (ψ p.1)
      ∂(M.ν.withDensity fun p => ENNReal.ofReal (M.f p.1 p.2 β)) ≠ ⊤ :=
    hintβ.lintegral_lt_top.ne
  have hintb : Integrable (fun p : ℝ × Y => ψ p.1)
      (M.ν.withDensity fun p => ENNReal.ofReal (M.f p.1 p.2 b)) :=
    (lintegral_ofReal_ne_top_iff_integrable (hhm.aemeasurable.mono_ac hQb).aestronglyMeasurable
      (hQb.ae_le hh0)).1 (ne_top_of_le_ne_top hfinβ hle')
  refine ⟨((aux_gen_law_integrable_iff hfb hf0b _).1 hintb).congr
    (Eventually.of_forall fun p => mul_comm _ _), ?_⟩
  have e1 : ∫ p, ψ p.1 * M.f p.1 p.2 b ∂M.ν =
      ∫ p, ψ p.1 ∂(M.ν.withDensity fun p => ENNReal.ofReal (M.f p.1 p.2 b)) := by
    rw [aux_gen_law_integral hfb hf0b]
    congr 1
    ext p
    ring
  have e2 : ∫ p, ψ p.1 * M.f p.1 p.2 β ∂M.ν =
      ∫ p, ψ p.1 ∂(M.ν.withDensity fun p => ENNReal.ofReal (M.f p.1 p.2 β)) := by
    rw [aux_gen_law_integral hfβ hf0β]
    congr 1
    ext p
    ring
  rw [e1, e2, integral_eq_lintegral_of_nonneg_ae (hQb.ae_le hh0)
      (hhm.aemeasurable.mono_ac hQb).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (hQβ.ae_le hh0)
      (hhm.aemeasurable.mono_ac hQβ).aestronglyMeasurable]
  exact ENNReal.toReal_mono hfinβ hle'

-- (Internal helper, not a book item.)
lemma aux_gen_integral_continuousWithinAt_of_dominated (hM : M.Standing) {b₀ : ℝ}
    (hb₀ : b₀ ∈ M.A) {h g : ℝ × Y → ℝ} (hh : AEStronglyMeasurable h M.ν)
    (hhg : ∀ᵐ p ∂M.ν, |h p| ≤ g p)
    (hg : ∀ b ∈ M.A, Integrable (fun p => g p * M.f p.1 p.2 b) M.ν)
    (hgc : ContinuousWithinAt (fun b => ∫ p, g p * M.f p.1 p.2 b ∂M.ν) M.A b₀) :
    ContinuousWithinAt (fun b => ∫ p, h p * M.f p.1 p.2 b ∂M.ν) M.A b₀ := by
  have hmem : ∀ᶠ b in 𝓝[M.A] b₀, b ∈ M.A := self_mem_nhdsWithin
  have hg0 : 0 ≤ᵐ[M.ν] g := hhg.mono fun p hp => (abs_nonneg _).trans hp
  have hS := aux_gen_scheffe' (l := 𝓝[M.A] b₀) (F := fun b p => g p * M.f p.1 p.2 b)
    (f := fun p => g p * M.f p.1 p.2 b₀) (hmem.mono fun b hb => hg b hb) (hg b₀ hb₀)
    (hmem.mono fun b hb => by
      filter_upwards [hg0, hM.support b hb] with p h1 h2
      exact mul_nonneg h1 h2.le)
    hgc.tendsto
    (Eventually.of_forall fun p => tendsto_const_nhds.mul
      (((hM.derivs_wellDefined b₀ hb₀).2 p.1 p.2).1.continuousWithinAt.tendsto))
  have hhi : ∀ b ∈ M.A, Integrable (fun p => h p * M.f p.1 p.2 b) M.ν := fun b hb =>
    (hg b hb).mono' (hh.mul (hM.density b hb).1.aestronglyMeasurable) (by
      filter_upwards [hhg, hM.support b hb] with p h1 h2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2]
      exact mul_le_mul_of_nonneg_right h1 h2.le)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun b => norm_nonneg _) ?_ hS
  filter_upwards [hmem] with b hb
  rw [← integral_sub (hhi b hb) (hhi b₀ hb₀)]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun p => norm_nonneg _) ((hg b hb).sub (hg b₀ hb₀)).abs ?_)
  filter_upwards [hhg] with p hp
  rw [Real.norm_eq_abs]
  have hg0p : 0 ≤ g p := (abs_nonneg _).trans hp
  calc |h p * M.f p.1 p.2 b - h p * M.f p.1 p.2 b₀|
      = |h p| * |M.f p.1 p.2 b - M.f p.1 p.2 b₀| := by rw [← mul_sub, abs_mul]
    _ ≤ g p * |M.f p.1 p.2 b - M.f p.1 p.2 b₀| := mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    _ = |g p * M.f p.1 p.2 b - g p * M.f p.1 p.2 b₀| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hg0p]

-- (Internal helper, not a book item.)
lemma aux_gen_tail_integral_tendsto {ν : Measure (ℝ × Y)} {F : ℝ × Y → ℝ}
    (hint : Integrable F ν) :
    Tendsto (fun n : ℕ => ∫ p in Prod.fst ⁻¹' Ioi (n : ℝ), F p ∂ν) atTop (𝓝 0) := by
  have hmono : Monotone (fun n : ℕ => (Prod.fst ⁻¹' Iic (n : ℝ) : Set (ℝ × Y))) :=
    fun m n hmn => preimage_mono (Iic_subset_Iic.2 (Nat.cast_le.2 hmn))
  have hunion : (⋃ n : ℕ, (Prod.fst ⁻¹' Iic (n : ℝ) : Set (ℝ × Y))) = univ :=
    iUnion_eq_univ_iff.2 fun p => (exists_nat_ge p.1).imp fun _ h => h
  have hT := tendsto_setIntegral_of_monotone (f := F) (μ := ν)
    (fun n : ℕ => measurable_fst (measurableSet_Iic (a := (n : ℝ)))) hmono
    (by rw [hunion]; exact hint.integrableOn)
  rw [hunion, setIntegral_univ] at hT
  have hcompl : ∀ n : ℕ, ∫ p in Prod.fst ⁻¹' Ioi (n : ℝ), F p ∂ν =
      (∫ p, F p ∂ν) - ∫ p in Prod.fst ⁻¹' Iic (n : ℝ), F p ∂ν := by
    intro n
    have := integral_add_compl (μ := ν) (f := F)
      (measurable_fst (measurableSet_Iic (a := (n : ℝ)))) hint
    have e : (Prod.fst ⁻¹' Iic (n : ℝ) : Set (ℝ × Y))ᶜ = Prod.fst ⁻¹' Ioi (n : ℝ) := by
      rw [← preimage_compl, compl_Iic]
    rw [e] at this
    linarith
  simp_rw [hcompl]
  have := (tendsto_const_nhds (x := ∫ p, F p ∂ν)).sub hT
  simpa using this

-- (Internal helper, not a book item.)
lemma aux_gen_truncation_continuousWithinAt (hM : M.Standing) (hFa : M.FaNonpos)
    (hA : IsPreconnected M.A) {β : ℝ} (hβ : β ∈ M.A) (hAβ : ∀ b ∈ M.A, b ≤ β) {S : Set ℝ}
    (hS : ∀ᵐ p ∂M.ν, p.1 ∈ S) {g : ℝ → ℝ} (hgm : Measurable g) (hg : MonotoneOn g S)
    (hg0 : ∀ x ∈ S, 0 ≤ g x) (hint : Integrable (fun p : ℝ × Y => g p.1 * M.f p.1 p.2 β) M.ν)
    {b₀ : ℝ} (hb₀ : b₀ ∈ M.A) :
    ContinuousWithinAt (fun b => ∫ p, g p.1 * M.f p.1 p.2 b ∂M.ν) M.A b₀ := by
  have hfβ := (hM.density β hβ).1
  have hg0' : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => g p.1 := by
    filter_upwards [hS] with p hp using hg0 _ hp
  have hgpm : Measurable (fun p : ℝ × Y => g p.1) := hgm.comp measurable_fst
  -- the tails at β vanish
  have htailβ : Tendsto (fun N : ℕ => ∫ p, max (g p.1 - N) 0 * M.f p.1 p.2 β ∂M.ν) atTop
      (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun p => g p.1 * M.f p.1 p.2 β)
      (F := fun N : ℕ => fun p : ℝ × Y => max (g p.1 - N) 0 * M.f p.1 p.2 β)
      (f := fun _ => (0 : ℝ))
      (fun N => (((hgpm.sub measurable_const).max measurable_const).aestronglyMeasurable).mul
        hfβ.aestronglyMeasurable) hint ?_ ?_
    · simpa using this
    · intro N
      filter_upwards [hg0', hM.support β hβ] with p h1 h2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2, abs_of_nonneg (le_max_right _ _)]
      refine mul_le_mul_of_nonneg_right (max_le ?_ h1) h2.le
      linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · filter_upwards with p
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (g p.1)
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
      rw [max_eq_right (by linarith [(Nat.cast_le.2 hN : (N₀ : ℝ) ≤ N)]), zero_mul]
  -- decomposition g = min g N + max (g - N) 0 and the bounds
  have hdec : ∀ (N : ℕ) (b : ℝ), b ∈ M.A → ∫ p, g p.1 * M.f p.1 p.2 b ∂M.ν =
      (∫ p, min (g p.1) N * M.f p.1 p.2 b ∂M.ν) +
        ∫ p, max (g p.1 - N) 0 * M.f p.1 p.2 b ∂M.ν := by
    intro N b hb
    have hgb := (aux_gen_fosd_transfer_le hM hFa hA hb hβ (hAβ b hb) hS hgm hg hg0 hint).1
    have h1 : Integrable (fun p : ℝ × Y => min (g p.1) N * M.f p.1 p.2 b) M.ν :=
      (hM.density b hb).1.bdd_mul ((hgpm.min measurable_const).aestronglyMeasurable) (c := N) (by
        filter_upwards [hg0'] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hp (Nat.cast_nonneg N))]
        exact min_le_right _ _)
    have h2 : Integrable (fun p : ℝ × Y => max (g p.1 - N) 0 * M.f p.1 p.2 b) M.ν :=
      hgb.mono' ((((hgpm.sub measurable_const).max measurable_const).aestronglyMeasurable).mul
        (hM.density b hb).1.aestronglyMeasurable) (by
        filter_upwards [hg0', hM.support b hb] with p hp hfp
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp, abs_of_nonneg (le_max_right _ _)]
        refine mul_le_mul_of_nonneg_right (max_le ?_ hp) hfp.le
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    rw [← integral_add h1 h2]
    congr 1
    ext p
    rcases le_total (g p.1) N with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have htailb : ∀ (N : ℕ) (b : ℝ), b ∈ M.A →
      ∫ p, max (g p.1 - N) 0 * M.f p.1 p.2 b ∂M.ν ≤
        ∫ p, max (g p.1 - N) 0 * M.f p.1 p.2 β ∂M.ν := by
    intro N b hb
    refine (aux_gen_fosd_transfer_le hM hFa hA hb hβ (hAβ b hb) hS
      ((hgm.sub measurable_const).max measurable_const) ?_ (fun x _ => le_max_right _ _) ?_).2
    · intro x hx x' hx' hxx'
      exact max_le_max (sub_le_sub_right (hg hx hx' hxx') _) le_rfl
    · refine hint.mono'
        ((((hgpm.sub measurable_const).max measurable_const).aestronglyMeasurable).mul
          hfβ.aestronglyMeasurable) ?_
      filter_upwards [hg0', hM.support β hβ] with p hp hfp
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp, abs_of_nonneg (le_max_right _ _)]
      refine mul_le_mul_of_nonneg_right (max_le ?_ hp) hfp.le
      linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have htail0 : ∀ (N : ℕ) (b : ℝ), b ∈ M.A →
      0 ≤ ∫ p, max (g p.1 - N) 0 * M.f p.1 p.2 b ∂M.ν := by
    intro N b hb
    refine integral_nonneg_of_ae ?_
    filter_upwards [hM.support b hb] with p hfp
    exact mul_nonneg (le_max_right _ _) hfp.le
  -- the ε/3 argument
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (htailβ.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).exists
  have hcN : ContinuousWithinAt (fun b => ∫ p, min (g p.1) N * M.f p.1 p.2 b ∂M.ν) M.A b₀ :=
    aux_gen_continuousWithinAt_phi hM hb₀ (η := fun p => min (g p.1) N)
      ((hgpm.min measurable_const).aestronglyMeasurable) (by
        filter_upwards [hg0'] with p hp
        rw [abs_of_nonneg (le_min hp (Nat.cast_nonneg N))]
        exact min_le_right _ _)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 hcN (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {b} hb hbd => ?_⟩
  have h1 := hδ' hb hbd
  rw [Real.dist_eq] at h1 ⊢
  rw [hdec N b hb, hdec N b₀ hb₀]
  have t1 := htailb N b hb
  have t2 := htailb N b₀ hb₀
  have t3 := htail0 N b hb
  have t4 := htail0 N b₀ hb₀
  have hN' : ∫ p, max (g p.1 - N) 0 * M.f p.1 p.2 β ∂M.ν < ε / 3 := hN
  rw [abs_lt] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

-- (Internal helper, not a book item.)
lemma aux_gen_steer_inClass (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) :
    M.InClass (payoffOnly (auxGenSteer M t ε K L)) ∧
    AEStronglyMeasurable (fun p : ℝ × Y => M.U (auxGenSteer M t ε K L p.1)) M.ν ∧
    ∀ᵐ p ∂M.ν, M.U M.c ≤ M.U (t p.1) ∧
      M.U (t p.1) ≤ M.U (auxGenSteer M t ε K L p.1) ∧
      M.U (auxGenSteer M t ε K L p.1) ≤ M.U (M.d + p.1) := by
  obtain ⟨hr, -⟩ := aux_gen_steer_aemeasurable hM hG hU ht hb hε hL
  have hae := aux_gen_steer_ae hM hG hU ht (K := K) hε hL
  have hUr : AEStronglyMeasurable (fun p : ℝ × Y => M.U (auxGenSteer M t ε K L p.1)) M.ν :=
    (aux_continuous_U hM).comp_aestronglyMeasurable hr.aestronglyMeasurable
  have hbd : ∀ᵐ p ∂M.ν, M.U M.c ≤ M.U (t p.1) ∧
      M.U (t p.1) ≤ M.U (auxGenSteer M t ε K L p.1) ∧
      M.U (auxGenSteer M t ε K L p.1) ≤ M.U (M.d + p.1) := by
    filter_upwards [hae] with p hp
    obtain ⟨-, -, -, -, -, -, h7, h8, h9, -, -⟩ := hp
    exact ⟨h7, h8, h9⟩
  refine ⟨⟨?_, fun b' hb' => ?_⟩, hUr, hbd⟩
  · filter_upwards [hae, ht.1] with p hp ht1
    obtain ⟨-, -, -, -, h5, -⟩ := hp
    exact ⟨ht1.1.trans h5.1, h5.2⟩
  · refine (((hM.density b' hb').1.const_mul |M.U M.c|).add (hg b' hb')).mono'
      (hUr.mul (hM.density b' hb').1.aestronglyMeasurable) ?_
    filter_upwards [hbd, hM.support b' hb'] with p hp hfp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp, Pi.add_apply]
    have hb' : |M.U (auxGenSteer M t ε K L p.1)| ≤ |M.U M.c| + (M.U (M.d + p.1) - M.U M.c) := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (M.U M.c), le_abs_self (M.U M.c), hp.1, hp.2.1, hp.2.2]
    calc |M.U (auxGenSteer M t ε K L p.1)| * M.f p.1 p.2 b'
        ≤ (|M.U M.c| + (M.U (M.d + p.1) - M.U M.c)) * M.f p.1 p.2 b' :=
          mul_le_mul_of_nonneg_right hb' hfp.le
      _ = _ := by ring

-- (Internal helper, not a book item.)
lemma aux_gen_steer_gain_bounds (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) :
    M.agentEU (payoffOnly (auxGenSteer M t ε K L)) b = M.agentEU (payoffOnly t) b +
      ∫ p, (M.U (auxGenSteer M t ε K L p.1) - M.U (t p.1)) * M.f p.1 p.2 b ∂M.ν ∧
    ε * ∫ p, auxGenSteerPsi M t ε K L p.1 * M.f p.1 p.2 b ∂M.ν ≤
      ∫ p, (M.U (auxGenSteer M t ε K L p.1) - M.U (t p.1)) * M.f p.1 p.2 b ∂M.ν ∧
    ∫ p, (M.U (auxGenSteer M t ε K L p.1) - M.U (t p.1)) * M.f p.1 p.2 b ∂M.ν ≤
      ε * ∫ p, auxGenSteerPsi M t ε K L p.1 * M.f p.1 p.2 b ∂M.ν +
        ∫ p in Prod.fst ⁻¹' Ioi K, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν := by
  obtain ⟨hcls, hUr, hbd⟩ := aux_gen_steer_inClass hM hG hU ht hb hε hL hg
  have hae := aux_gen_steer_ae hM hG hU ht (K := K) hε hL
  obtain ⟨-, hψ⟩ := aux_gen_steer_aemeasurable hM hG hU ht hb hε hL
  have hfb := (hM.density b hb).1
  have hUri : Integrable
      (fun p : ℝ × Y => M.U (auxGenSteer M t ε K L p.1) * M.f p.1 p.2 b) M.ν := hcls.2 b hb
  have hUti : Integrable (fun p : ℝ × Y => M.U (t p.1) * M.f p.1 p.2 b) M.ν := ht.2 b hb
  have hdiff : Integrable
      (fun p : ℝ × Y => (M.U (auxGenSteer M t ε K L p.1) - M.U (t p.1)) * M.f p.1 p.2 b) M.ν :=
    (hUri.sub hUti).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
  have hψi : Integrable
      (fun p : ℝ × Y => auxGenSteerPsi M t ε K L p.1 * M.f p.1 p.2 b) M.ν := by
    refine hfb.bdd_mul hψ.aestronglyMeasurable (c := L) ?_
    filter_upwards [hae] with p hp
    obtain ⟨h1, h2, -⟩ := hp
    rw [Real.norm_eq_abs]
    unfold auxGenSteerPsi
    split_ifs
    · rw [abs_of_nonneg h1]; exact h2
    · simpa using hL
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_gen_agentEU_eq hM hb hUri, aux_gen_agentEU_eq hM hb hUti]
    have e : ∫ p, (M.U (auxGenSteer M t ε K L p.1) - M.U (t p.1)) * M.f p.1 p.2 b ∂M.ν =
        (∫ p, M.U (auxGenSteer M t ε K L p.1) * M.f p.1 p.2 b ∂M.ν) -
          ∫ p, M.U (t p.1) * M.f p.1 p.2 b ∂M.ν := by
      rw [← integral_sub hUri hUti]
      congr 1
      ext p
      ring
    rw [e]
    simp only [payoffOnly]
    ring
  · rw [← integral_const_mul]
    refine integral_mono_ae (hψi.const_mul ε) hdiff ?_
    filter_upwards [hae, hM.support b hb] with p hp hfp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hfp.le
    rw [h6]
    unfold auxGenSteerPsi
    have hroom' : (0 : ℝ) ≤ M.U (M.d + p.1) - M.U (t p.1) := le_trans (mul_nonneg hε h1) h3
    split_ifs
    · linarith
    · simpa using hroom'
  · have hS : MeasurableSet (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)) :=
      measurable_fst measurableSet_Ioi
    have hind : Integrable ((Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)).indicator
        (fun p => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b)) M.ν := (hg b hb).indicator hS
    have e : ε * ∫ p, auxGenSteerPsi M t ε K L p.1 * M.f p.1 p.2 b ∂M.ν +
        ∫ p in Prod.fst ⁻¹' Ioi K, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν =
        ∫ p, (ε * (auxGenSteerPsi M t ε K L p.1 * M.f p.1 p.2 b) +
          (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)).indicator
            (fun p => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) p) ∂M.ν := by
      rw [integral_add (hψi.const_mul ε) hind, integral_const_mul, integral_indicator hS]
    rw [e]
    refine integral_mono_ae hdiff ((hψi.const_mul ε).add hind) ?_
    filter_upwards [hae, hM.support b hb, ht.1] with p hp hfp ht1
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
    rw [h6]
    unfold auxGenSteerPsi
    by_cases hxK : p.1 ≤ K
    · have hnot : p ∉ (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)) := fun h =>
        (not_lt.2 hxK) (by simpa using h)
      rw [Set.indicator_of_notMem hnot, if_pos hxK, if_pos hxK]
      have : (M.U (t p.1) + ε * auxGenBonus M t ε L p.1 - M.U (t p.1)) * M.f p.1 p.2 b =
          ε * (auxGenBonus M t ε L p.1 * M.f p.1 p.2 b) := by ring
      rw [this, add_zero]
    · have hmem : p ∈ (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)) := by simpa using not_le.1 hxK
      rw [Set.indicator_of_mem hmem, if_neg hxK, if_neg hxK]
      have : (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b ≤
          (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b :=
        mul_le_mul_of_nonneg_right (by linarith) hfp.le
      linarith

-- (Internal helper, not a book item.)
lemma aux_gen_exists_best_response (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    {r t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    (hrm : AEStronglyMeasurable (fun p : ℝ × Y => M.U (r p.1)) M.ν)
    (hrb : ∀ᵐ p ∂M.ν,
      M.U M.c ≤ M.U (t p.1) ∧ M.U (t p.1) ≤ M.U (r p.1) ∧ M.U (r p.1) ≤ M.U (M.d + p.1))
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν)
    (hgc : ∀ b₀ ∈ M.A, ContinuousWithinAt
      (fun b => ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) M.A b₀)
    {G₀ : ℝ} (hG₀ : ∀ b ∈ M.A, ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤ G₀)
    {a' : ℝ} (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t)) M.A a')
    {C₀ : ℝ} (hC₀ : M.U M.c + G₀ - M.agentEU (payoffOnly t) a' ≤ C₀)
    (hVc : IsCompact (M.A ∩ {b | M.V b ≤ C₀})) :
    ∃ b ∈ M.A, M.V b ≤ C₀ ∧ Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly r)) M.A b := by
  have ha' : a' ∈ M.A := hmax.1
  have hri : ∀ b ∈ M.A, Integrable (fun p : ℝ × Y => M.U (r p.1) * M.f p.1 p.2 b) M.ν := by
    intro b hb
    refine (((hM.density b hb).1.const_mul |M.U M.c|).add (hg b hb)).mono'
      (hrm.mul (hM.density b hb).1.aestronglyMeasurable) ?_
    filter_upwards [hrb, hM.support b hb] with p hp hfp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp, Pi.add_apply]
    have hb' : |M.U (r p.1)| ≤ |M.U M.c| + (M.U (M.d + p.1) - M.U M.c) := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (M.U M.c), le_abs_self (M.U M.c), hp.1, hp.2.1, hp.2.2]
    calc |M.U (r p.1)| * M.f p.1 p.2 b
        ≤ (|M.U M.c| + (M.U (M.d + p.1) - M.U M.c)) * M.f p.1 p.2 b :=
          mul_le_mul_of_nonneg_right hb' hfp.le
      _ = _ := by ring
  have hWr : ∀ b ∈ M.A, M.agentEU (payoffOnly r) b =
      (∫ p, M.U (r p.1) * M.f p.1 p.2 b ∂M.ν) - M.V b :=
    fun b hb => aux_gen_agentEU_eq hM hb (hri b hb)
  have hWt : ∀ b ∈ M.A, M.agentEU (payoffOnly t) b =
      (∫ p, M.U (t p.1) * M.f p.1 p.2 b ∂M.ν) - M.V b :=
    fun b hb => aux_gen_agentEU_eq hM hb (ht.2 b hb)
  have hge : ∀ b ∈ M.A, M.agentEU (payoffOnly t) b ≤ M.agentEU (payoffOnly r) b := by
    intro b hb
    rw [hWr b hb, hWt b hb]
    have : (∫ p, M.U (t p.1) * M.f p.1 p.2 b ∂M.ν) ≤
        ∫ p, M.U (r p.1) * M.f p.1 p.2 b ∂M.ν :=
      integral_mono_ae (ht.2 b hb) (hri b hb) (by
        filter_upwards [hrb, hM.support b hb] with p hp hfp
        exact mul_le_mul_of_nonneg_right hp.2.1 hfp.le)
    linarith
  have hle : ∀ b ∈ M.A, M.agentEU (payoffOnly r) b ≤ M.U M.c + G₀ - M.V b := by
    intro b hb
    rw [hWr b hb]
    have hdint : Integrable (fun p : ℝ × Y => M.U (M.d + p.1) * M.f p.1 p.2 b) M.ν :=
      (((hM.density b hb).1.const_mul (M.U M.c)).add (hg b hb)).congr
        (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
    have h1 : (∫ p, M.U (r p.1) * M.f p.1 p.2 b ∂M.ν) ≤
        ∫ p, M.U (M.d + p.1) * M.f p.1 p.2 b ∂M.ν :=
      integral_mono_ae (hri b hb) hdint (by
        filter_upwards [hrb, hM.support b hb] with p hp hfp
        exact mul_le_mul_of_nonneg_right hp.2.2 hfp.le)
    have h2 : ∫ p, M.U (M.d + p.1) * M.f p.1 p.2 b ∂M.ν =
        M.U M.c + ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν := by
      have : ∫ p, M.U (M.d + p.1) * M.f p.1 p.2 b ∂M.ν =
          ∫ p, (M.U M.c * M.f p.1 p.2 b + (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) ∂M.ν := by
        congr 1
        ext p
        ring
      rw [this, integral_add ((hM.density b hb).1.const_mul _) (hg b hb), integral_const_mul,
        (hM.density b hb).2, mul_one]
    have h3 := hG₀ b hb
    linarith
  have hSA : M.A ∩ {b | M.V b ≤ C₀} ⊆ M.A := inter_subset_left
  have ha'S : a' ∈ M.A ∩ {b | M.V b ≤ C₀} := by
    refine ⟨ha', ?_⟩
    change M.V a' ≤ C₀
    have h1 := hge a' ha'
    have h2 := hle a' ha'
    linarith
  have hcont : ContinuousOn (M.agentEU (payoffOnly r)) (M.A ∩ {b | M.V b ≤ C₀}) := by
    intro b hb
    have hc1 : ContinuousWithinAt
        (fun b => ∫ p, (M.U (r p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) M.A b :=
      aux_gen_integral_continuousWithinAt_of_dominated hM (hSA hb)
        (hrm.sub aestronglyMeasurable_const) (by
          filter_upwards [hrb] with p hp
          rw [abs_of_nonneg (by linarith [hp.1, hp.2.1])]
          linarith [hp.2.2]) hg (hgc b (hSA hb))
    have hc2 : ContinuousWithinAt M.V M.A b := (hV b (hSA hb)).1.continuousWithinAt
    have key : ∀ b' ∈ M.A, M.agentEU (payoffOnly r) b' =
        M.U M.c + (∫ p, (M.U (r p.1) - M.U M.c) * M.f p.1 p.2 b' ∂M.ν) - M.V b' := by
      intro b' hb'
      rw [hWr b' hb']
      have : ∫ p, M.U (r p.1) * M.f p.1 p.2 b' ∂M.ν =
          ∫ p, (M.U M.c * M.f p.1 p.2 b' + (M.U (r p.1) - M.U M.c) * M.f p.1 p.2 b') ∂M.ν := by
        congr 1
        ext p
        ring
      have hi : Integrable (fun p : ℝ × Y => (M.U (r p.1) - M.U M.c) * M.f p.1 p.2 b') M.ν :=
        ((hri b' hb').sub ((hM.density b' hb').1.const_mul _)).congr
          (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
      rw [this, integral_add ((hM.density b' hb').1.const_mul _) hi, integral_const_mul,
        (hM.density b' hb').2, mul_one]
    have : ContinuousWithinAt (M.agentEU (payoffOnly r)) M.A b := by
      refine ((continuousWithinAt_const.add hc1).sub hc2).congr_of_eventuallyEq ?_ (key b (hSA hb))
      filter_upwards [self_mem_nhdsWithin] with b' hb' using key b' hb'
    exact this.mono hSA
  obtain ⟨b, hbS, hbmax⟩ := hVc.exists_isMaxOn ⟨a', ha'S⟩ hcont
  refine ⟨b, hSA hbS, hbS.2, hSA hbS, fun b' hb' => ?_⟩
  by_cases hb'S : b' ∈ M.A ∩ {b | M.V b ≤ C₀}
  · exact isMaxOn_iff.1 hbmax b' hb'S
  · have hV' : C₀ < M.V b' := by
      by_contra h
      exact hb'S ⟨hb', not_lt.1 h⟩
    have h1 := hle b' hb'
    have h2 := hge a' ha'
    have h3 : M.agentEU (payoffOnly r) a' ≤ M.agentEU (payoffOnly r) b :=
      isMaxOn_iff.1 hbmax a' ha'S
    linarith

-- (Internal helper, not a book item.)
theorem aux_gen_principal_integrable_of_secondBest_general (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {s : ℝ → ℝ} {a : ℝ} (hsb : M.IsSecondBest s a)
    {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t)) {a' : ℝ}
    (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t)) M.A a')
    (hIR : M.Hbar ≤ M.agentEU (payoffOnly t) a')
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν)
    (hgc : ∀ b₀ ∈ M.A, ContinuousWithinAt
      (fun b => ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) M.A b₀)
    {G₀ : ℝ} (hG₀ : ∀ b ∈ M.A, ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤ G₀)
    {C₀ : ℝ} (hC₀ : M.U M.c + G₀ - M.agentEU (payoffOnly t) a' ≤ C₀)
    (hVc : IsCompact (M.A ∩ {b | M.V b ≤ C₀}))
    (htail : ∀ η > 0, ∀ᶠ K : ℕ in atTop, ∀ b ∈ M.A ∩ {b | M.V b ≤ C₀},
      ∫ p in Prod.fst ⁻¹' Ioi (K : ℝ), (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤ η) :
    Integrable (fun p : ℝ × Y => M.G (p.1 - t p.1) * M.f p.1 p.2 a') M.ν := by
  by_contra hnot
  have ha' : a' ∈ M.A := hmax.1
  have hfa := (hM.density a' ha').1
  have hf0 : ∀ b ∈ M.A, 0 ≤ᵐ[M.ν] fun p : ℝ × Y => M.f p.1 p.2 b := fun b hb =>
    (hM.support b hb).mono fun p hp => hp.le
  have hkb := aux_gen_G_rule_bounds hM hG ht
  have hk0 : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => M.G (p.1 - t p.1) - M.G (-M.d) :=
    hkb.mono fun p hp => by
      change (0 : ℝ) ≤ M.G (p.1 - t p.1) - M.G (-M.d)
      linarith [hp.1]
  have hkm : AEStronglyMeasurable (fun p : ℝ × Y => M.G (p.1 - t p.1) - M.G (-M.d)) M.ν :=
    ((aux_continuous_G hM).comp_aestronglyMeasurable
      (measurable_fst.aemeasurable.sub
        (aux_gen_aemeasurable_rule hM hU (σ := payoffOnly t) ht ha')).aestronglyMeasurable).sub
      aestronglyMeasurable_const
  have hknot : ¬ Integrable
      (fun p : ℝ × Y => (M.G (p.1 - t p.1) - M.G (-M.d)) * M.f p.1 p.2 a') M.ν := fun h =>
    hnot ((h.add (hfa.const_mul (M.G (-M.d)))).congr
      (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring))
  obtain ⟨L, hL⟩ := aux_gen_exists_truncation_level hkm hk0 hfa (hf0 a' ha') hknot
    (M.principalEU (payoffOnly s) a - M.G (-M.d) + 1)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨ε, hεpos, hεt⟩ :
      ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) :=
    ⟨fun n => 1 / ((n : ℝ) + 1), fun n => by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have hε0 : ∀ n, 0 ≤ ε n := fun n => (hεpos n).le
  have hKex : ∀ n : ℕ, ∃ K : ℕ, n ≤ K ∧ ∀ b ∈ M.A ∩ {b | M.V b ≤ C₀},
      ∫ p in Prod.fst ⁻¹' Ioi (K : ℝ), (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤
        ε n * ε n := by
    intro n
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htail (ε n * ε n) (mul_pos (hεpos n) (hεpos n)))
    exact ⟨max N n, le_max_right _ _, hN _ (le_max_left _ _)⟩
  choose K hKn hKtail using hKex
  have hcls := fun n => aux_gen_steer_inClass hM hG hU ht ha' (K := (K n : ℝ))
    (L := (L : ℝ)) (hε0 n) hL0 hg
  have hbex : ∀ n : ℕ, ∃ b ∈ M.A, M.V b ≤ C₀ ∧
      Rubinstein.Lecture03.IsArgmax
        (M.agentEU (payoffOnly (auxGenSteer M t (ε n) (K n) L))) M.A b :=
    fun n => aux_gen_exists_best_response hM hV ht (hcls n).2.1 (hcls n).2.2 hg hgc hG₀
      hmax hC₀ hVc
  choose b hbA hbV hbarg using hbex
  have hbS : ∀ n, b n ∈ M.A ∩ {b | M.V b ≤ C₀} := fun n => ⟨hbA n, hbV n⟩
  have hgain := fun n (b' : ℝ) (hb' : b' ∈ M.A) =>
    aux_gen_steer_gain_bounds hM hG hU ht hb' (K := (K n : ℝ)) (L := (L : ℝ)) (hε0 n)
      hL0 hg
  have hae := fun n => aux_gen_steer_ae hM hG hU ht (K := (K n : ℝ)) (L := (L : ℝ)) (hε0 n) hL0
  have hψ0 : ∀ n, ∀ b' ∈ M.A,
      0 ≤ ∫ p, auxGenSteerPsi M t (ε n) (K n) L p.1 * M.f p.1 p.2 b' ∂M.ν := by
    intro n b' hb'
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae n, hf0 b' hb'] with p hp hfp
    refine mul_nonneg ?_ hfp
    unfold auxGenSteerPsi
    split_ifs
    · exact hp.1
    · exact le_rfl
  have hWta' : ∀ n, M.agentEU (payoffOnly t) a' ≤
      M.agentEU (payoffOnly (auxGenSteer M t (ε n) (K n) L)) a' := by
    intro n
    obtain ⟨h1, h2, -⟩ := hgain n a' ha'
    have := mul_nonneg (hε0 n) (hψ0 n a' ha')
    linarith
  have hfeas : ∀ n, M.IsFeasible (payoffOnly (auxGenSteer M t (ε n) (K n) L)) (b n) := by
    intro n
    refine ⟨(hcls n).1, aux_gen_steer_G_integrable hM hG hU ht (hbA n) (K := (K n : ℝ))
      (hε0 n) hL0, ?_, hbarg n⟩
    have := (hbarg n).2 a' ha'
    linarith [hWta' n, hIR]
  have hP := fun n => hsb.2 _ _ (hfeas n)
  have hsteer : ∀ n, ∫ p, auxGenSteerPsi M t (ε n) (K n) L p.1 * M.f p.1 p.2 a' ∂M.ν ≤
      (∫ p, auxGenSteerPsi M t (ε n) (K n) L p.1 * M.f p.1 p.2 (b n) ∂M.ν) + ε n := by
    intro n
    obtain ⟨e1, l1, -⟩ := hgain n a' ha'
    obtain ⟨e2, -, u2⟩ := hgain n (b n) (hbA n)
    have hargb := (hbarg n).2 a' ha'
    have hargt := hmax.2 (b n) (hbA n)
    have htail' := hKtail n (b n) (hbS n)
    have key : ε n * ∫ p, auxGenSteerPsi M t (ε n) (K n) L p.1 * M.f p.1 p.2 a' ∂M.ν ≤
        ε n * ((∫ p, auxGenSteerPsi M t (ε n) (K n) L p.1 * M.f p.1 p.2 (b n) ∂M.ν) +
          ε n) := by
      rw [mul_add]
      linarith
    exact le_of_mul_le_mul_left key (hεpos n)
  obtain ⟨bb, hbbS, φ, hφ, hφlim⟩ := hVc.tendsto_subseq hbS
  have hbbA : bb ∈ M.A := hbbS.1
  have hdens : ∀ p : ℝ × Y,
      Tendsto (fun j => M.f p.1 p.2 (b (φ j))) atTop (𝓝 (M.f p.1 p.2 bb)) := fun p =>
    (((hM.derivs_wellDefined bb hbbA).2 p.1 p.2).1.continuousWithinAt.tendsto).comp
      (tendsto_nhdsWithin_iff.2 ⟨hφlim, Eventually.of_forall fun j => hbA (φ j)⟩)
  have hεφ : Tendsto (fun j => ε (φ j)) atTop (𝓝 0) := hεt.comp hφ.tendsto_atTop
  have hKφ : ∀ x : ℝ, ∀ᶠ j in atTop, x ≤ ((K (φ j) : ℕ) : ℝ) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge x
    filter_upwards [eventually_ge_atTop N] with j hj
    have h1 : N ≤ K (φ j) := hj.trans ((hφ.id_le j).trans (hKn (φ j)))
    exact hN.trans (Nat.cast_le.2 h1)
  have hlim := aux_gen_steer_tendsto hM hG hU ht (ε := fun j => ε (φ j))
    (K := fun j => ((K (φ j) : ℕ) : ℝ)) hL0 (fun j => hε0 (φ j)) hεφ hKφ
  have hFint : ∀ j, Integrable (fun p : ℝ × Y => M.f p.1 p.2 (b (φ j))) M.ν := fun j =>
    (hM.density _ (hbA (φ j))).1
  have hF0 : ∀ j, ∀ᵐ p ∂M.ν, 0 ≤ M.f p.1 p.2 (b (φ j)) := fun j => hf0 _ (hbA (φ j))
  have hFint' : ∀ j, ∫ p, M.f p.1 p.2 (b (φ j)) ∂M.ν = ∫ p, M.f p.1 p.2 bb ∂M.ν := by
    intro j
    rw [(hM.density _ (hbA (φ j))).2, (hM.density bb hbbA).2]
  have hψm : ∀ j, AEStronglyMeasurable
      (fun p : ℝ × Y => auxGenSteerPsi M t (ε (φ j)) (K (φ j)) L p.1) M.ν := fun j =>
    (aux_gen_steer_aemeasurable hM hG hU ht ha' (K := (K (φ j) : ℝ)) (L := (L : ℝ))
      (hε0 (φ j)) hL0).2.aestronglyMeasurable
  have hψb : ∀ j, ∀ᵐ p ∂M.ν, |auxGenSteerPsi M t (ε (φ j)) (K (φ j)) L p.1| ≤ L := by
    intro j
    filter_upwards [hae (φ j)] with p hp
    unfold auxGenSteerPsi
    split_ifs
    · rw [abs_of_nonneg hp.1]; exact hp.2.1
    · simp
  have hA' : Tendsto (fun j => ∫ p, auxGenSteerPsi M t (ε (φ j)) (K (φ j)) L p.1 *
      M.f p.1 p.2 (b (φ j)) ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν)) :=
    aux_gen_tendsto_integral_moving hFint (hM.density bb hbbA).1 hF0 hFint'
      (Eventually.of_forall hdens) hψm hψb (hlim.mono fun p hp => hp.1)
  have hB' : Tendsto (fun j => ∫ p, auxGenSteerPsi M t (ε (φ j)) (K (φ j)) L p.1 *
      M.f p.1 p.2 a' ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν)) :=
    aux_gen_tendsto_integral_moving (fun _ => hfa) hfa (fun _ => hf0 a' ha') (fun _ => rfl)
      (Eventually.of_forall fun p => tendsto_const_nhds) hψm hψb (hlim.mono fun p hp => hp.1)
  have hκm : ∀ j, AEStronglyMeasurable (fun p : ℝ × Y =>
      min (M.G (p.1 - auxGenSteer M t (ε (φ j)) (K (φ j)) L p.1) - M.G (-M.d))
        (L : ℝ)) M.ν := by
    intro j
    obtain ⟨hr, -⟩ := aux_gen_steer_aemeasurable hM hG hU ht ha' (K := (K (φ j) : ℝ))
      (L := (L : ℝ)) (hε0 (φ j)) hL0
    exact ((((aux_continuous_G hM).comp_aestronglyMeasurable
      (measurable_fst.aemeasurable.sub hr).aestronglyMeasurable).aemeasurable.sub
        aemeasurable_const).min aemeasurable_const).aestronglyMeasurable
  have hκb : ∀ j, ∀ᵐ p ∂M.ν,
      |min (M.G (p.1 - auxGenSteer M t (ε (φ j)) (K (φ j)) L p.1) - M.G (-M.d))
        (L : ℝ)| ≤ L := by
    intro j
    filter_upwards [hae (φ j)] with p hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hp
    rw [abs_of_nonneg (le_min h11 hL0)]
    exact min_le_right _ _
  have hC' : Tendsto (fun j => ∫ p,
      min (M.G (p.1 - auxGenSteer M t (ε (φ j)) (K (φ j)) L p.1) - M.G (-M.d)) (L : ℝ) *
        M.f p.1 p.2 (b (φ j)) ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν)) :=
    aux_gen_tendsto_integral_moving hFint (hM.density bb hbbA).1 hF0 hFint'
      (Eventually.of_forall hdens) hκm hκb (hlim.mono fun p hp => hp.2)
  have hΨle : (∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν) ≤
      ∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν := by
    have := le_of_tendsto_of_tendsto' hB' (hA'.add hεφ) fun j => hsteer (φ j)
    rwa [add_zero] at this
  have hev := hC'.eventually_const_lt (show
    (∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν) - 1 <
      ∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν by linarith)
  obtain ⟨j, hj⟩ := hev.exists
  have hPge := aux_gen_steer_principal_ge hM hG hU ht (hbA (φ j)) (K := (K (φ j) : ℝ))
    (L := (L : ℝ)) (hε0 (φ j)) hL0
  have hPj := hP (φ j)
  linarith

-- (Internal helper, not a book item.)
theorem aux_gen_principal_integrable_of_secondBest_bounded (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {Ub : ℝ} (hUb : ∀ w, M.c ≤ w → M.U w ≤ Ub)
    {s : ℝ → ℝ} {a : ℝ} (hsb : M.IsSecondBest s a)
    {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t)) {a' : ℝ}
    (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t)) M.A a')
    (hIR : M.Hbar ≤ M.agentEU (payoffOnly t) a')
    (hVc : IsCompact (M.A ∩ {b | M.V b ≤ Ub - M.agentEU (payoffOnly t) a'})) :
    Integrable (fun p : ℝ × Y => M.G (p.1 - t p.1) * M.f p.1 p.2 a') M.ν := by
  have ha' : a' ∈ M.A := hmax.1
  have hR0 : 0 ≤ Ub - M.U M.c := by linarith [hUb M.c le_rfl]
  have hR1 : 0 < Ub - M.U M.c + 1 := by linarith
  have hgS : ∀ᵐ p ∂M.ν, 0 ≤ M.U (M.d + p.1) - M.U M.c ∧
      M.U (M.d + p.1) - M.U M.c ≤ Ub - M.U M.c := by
    filter_upwards [ht.1, hU] with p hp hUp
    have hp' : t p.1 ∈ Icc M.c (M.d + p.1) := hp
    have hcd : M.c ≤ M.d + p.1 := hp'.1.trans hp'.2
    have hUm := (aux_strictMonoOn_U hM hUp).monotoneOn
    have : M.U M.c ≤ M.U (M.d + p.1) := hUm ⟨le_refl _, hcd⟩ ⟨hcd, le_refl _⟩ hcd
    exact ⟨by linarith, by linarith [hUb _ hcd]⟩
  have hgm : AEStronglyMeasurable (fun p : ℝ × Y => M.U (M.d + p.1) - M.U M.c) M.ν :=
    (((aux_continuous_U hM).measurable.comp (measurable_const.add measurable_fst)).sub
      measurable_const).aestronglyMeasurable
  have hgb : ∀ᵐ p ∂M.ν, |M.U (M.d + p.1) - M.U M.c| ≤ Ub - M.U M.c :=
    hgS.mono fun p hp => by rw [abs_of_nonneg hp.1]; exact hp.2
  have hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν :=
    fun b hb => (hM.density b hb).1.bdd_mul hgm (c := Ub - M.U M.c) (by
      filter_upwards [hgb] with p hp
      rw [Real.norm_eq_abs]
      exact hp)
  have hgc : ∀ b₀ ∈ M.A, ContinuousWithinAt
      (fun b => ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) M.A b₀ :=
    fun b₀ hb₀ => aux_gen_continuousWithinAt_phi hM hb₀ hgm hgb
  have hG₀ : ∀ b ∈ M.A,
      ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤ Ub - M.U M.c := by
    intro b hb
    have := integral_mono_ae (hg b hb) ((hM.density b hb).1.const_mul (Ub - M.U M.c)) (by
      filter_upwards [hgS, hM.support b hb] with p hp hfp
      exact mul_le_mul_of_nonneg_right hp.2 hfp.le)
    rwa [integral_const_mul, (hM.density b hb).2, mul_one] at this
  have hC₀ : M.U M.c + (Ub - M.U M.c) - M.agentEU (payoffOnly t) a' ≤
      Ub - M.agentEU (payoffOnly t) a' := by linarith
  have ha'S : a' ∈ M.A ∩ {b | M.V b ≤ Ub - M.agentEU (payoffOnly t) a'} := by
    refine ⟨ha', ?_⟩
    change M.V a' ≤ Ub - M.agentEU (payoffOnly t) a'
    have hWt := aux_gen_agentEU_eq hM ha' (ht.2 a' ha')
    have hle : (∫ p, M.U (t p.1) * M.f p.1 p.2 a' ∂M.ν) ≤
        ∫ p, Ub * M.f p.1 p.2 a' ∂M.ν := by
      refine integral_mono_ae (ht.2 a' ha') ((hM.density a' ha').1.const_mul Ub) ?_
      filter_upwards [ht.1, hM.support a' ha'] with p hp hfp
      exact mul_le_mul_of_nonneg_right (hUb _ hp.1) hfp.le
    rw [integral_const_mul, (hM.density a' ha').2, mul_one] at hle
    simp only [payoffOnly] at hWt
    linarith
  have htail : ∀ η > 0, ∀ᶠ K : ℕ in atTop,
      ∀ b ∈ M.A ∩ {b | M.V b ≤ Ub - M.agentEU (payoffOnly t) a'},
      ∫ p in Prod.fst ⁻¹' Ioi (K : ℝ), (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤ η := by
    intro η hη
    obtain ⟨β, hβS, hleβ⟩ :
        ∃ β ∈ M.A ∩ {b | M.V b ≤ Ub - M.agentEU (payoffOnly t) a'},
        ∀ b ∈ M.A ∩ {b | M.V b ≤ Ub - M.agentEU (payoffOnly t) a'}, b ≤ β :=
      ⟨_, hVc.sSup_mem ⟨a', ha'S⟩, fun b hb => le_csSup hVc.bddAbove hb⟩
    have hηR : 0 < η / (Ub - M.U M.c + 1) := div_pos hη hR1
    filter_upwards [aux_gen_uniform_upper_tail hM hFa hA hβS.1 hηR] with K hK b hbS
    have hP := hK b hbS.1 (hleβ b hbS)
    have h1 : ∫ p in Prod.fst ⁻¹' Ioi (K : ℝ), (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤
        ∫ p in Prod.fst ⁻¹' Ioi (K : ℝ), (Ub - M.U M.c) * M.f p.1 p.2 b ∂M.ν := by
      refine setIntegral_mono_ae (hg b hbS.1).integrableOn
        ((hM.density b hbS.1).1.const_mul _).integrableOn ?_
      filter_upwards [hgS, hM.support b hbS.1] with p hp hfp
      exact mul_le_mul_of_nonneg_right hp.2 hfp.le
    rw [integral_const_mul] at h1
    have h2 : (Ub - M.U M.c) * ∫ p in Prod.fst ⁻¹' Ioi (K : ℝ), M.f p.1 p.2 b ∂M.ν ≤
        (Ub - M.U M.c) * (η / (Ub - M.U M.c + 1)) := mul_le_mul_of_nonneg_left hP hR0
    have h3 : (Ub - M.U M.c) * (η / (Ub - M.U M.c + 1)) ≤ η := by
      have e : (Ub - M.U M.c) * (η / (Ub - M.U M.c + 1)) =
          η * ((Ub - M.U M.c) / (Ub - M.U M.c + 1)) := by ring
      rw [e]
      exact mul_le_of_le_one_right hη.le ((div_le_one hR1).2 (by linarith))
    linarith
  exact aux_gen_principal_integrable_of_secondBest_general hM hV hG hU hsb ht hmax hIR hg hgc hG₀
    hC₀ hVc htail

-- (Internal helper, not a book item.)
theorem aux_gen_principal_integrable_of_secondBest_compact (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {s : ℝ → ℝ} {a : ℝ} (hsb : M.IsSecondBest s a)
    {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t)) {a' : ℝ}
    (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t)) M.A a')
    (hIR : M.Hbar ≤ M.agentEU (payoffOnly t) a') (hAc : IsCompact M.A)
    (hUm : Integrable (fun p : ℝ × Y => M.U (M.d + p.1) * M.f p.1 p.2 (sSup M.A)) M.ν) :
    Integrable (fun p : ℝ × Y => M.G (p.1 - t p.1) * M.f p.1 p.2 a') M.ν := by
  have ha' : a' ∈ M.A := hmax.1
  have hβA : sSup M.A ∈ M.A := hAc.sSup_mem ⟨a', ha'⟩
  have hAβ : ∀ b ∈ M.A, b ≤ sSup M.A := fun b hb => le_csSup hAc.bddAbove hb
  have hS : ∀ᵐ p ∂M.ν, p.1 ∈ {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u} := by
    filter_upwards [ht.1, hU] with p h1 h2
    have h1' : t p.1 ∈ Icc M.c (M.d + p.1) := h1
    exact ⟨h1'.1.trans h1'.2, h2⟩
  have hgm : Measurable (fun x => M.U (M.d + x) - M.U M.c) :=
    ((aux_continuous_U hM).comp (continuous_const.add continuous_id)).measurable.sub
      measurable_const
  have hgmono : MonotoneOn (fun x => M.U (M.d + x) - M.U M.c)
      {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u} := by
    intro x hx x' hx' hxx'
    have hUm := (aux_strictMonoOn_U hM hx'.2).monotoneOn
    have : M.U (M.d + x) ≤ M.U (M.d + x') :=
      hUm ⟨hx.1, by linarith⟩ ⟨hx'.1, le_refl _⟩ (by linarith)
    change M.U (M.d + x) - M.U M.c ≤ M.U (M.d + x') - M.U M.c
    linarith
  have hg0 : ∀ x ∈ {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u},
      0 ≤ M.U (M.d + x) - M.U M.c := fun x hx => by
    have hUm := (aux_strictMonoOn_U hM hx.2).monotoneOn
    have : M.U M.c ≤ M.U (M.d + x) := hUm ⟨le_refl _, hx.1⟩ ⟨hx.1, le_refl _⟩ hx.1
    linarith
  have hgβ : Integrable
      (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 (sSup M.A)) M.ν :=
    (hUm.sub ((hM.density _ hβA).1.const_mul (M.U M.c))).congr
      (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
  have hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν :=
    fun b hb => (aux_gen_fosd_transfer_le hM hFa hA hb hβA (hAβ b hb) hS hgm hgmono hg0 hgβ).1
  have hG₀ : ∀ b ∈ M.A, ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤
      ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 (sSup M.A) ∂M.ν :=
    fun b hb => (aux_gen_fosd_transfer_le hM hFa hA hb hβA (hAβ b hb) hS hgm hgmono hg0 hgβ).2
  have hgc : ∀ b₀ ∈ M.A, ContinuousWithinAt
      (fun b => ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) M.A b₀ :=
    fun b₀ hb₀ => aux_gen_truncation_continuousWithinAt hM hFa hA hβA hAβ hS hgm hgmono hg0 hgβ hb₀
  have hVcont : ContinuousOn M.V M.A := fun b hb => (hV b hb).1.continuousWithinAt
  have hVc : IsCompact (M.A ∩ {b | M.V b ≤ M.U M.c +
      (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 (sSup M.A) ∂M.ν) -
        M.agentEU (payoffOnly t) a'}) :=
    hAc.of_isClosed_subset (hVcont.preimage_isClosed_of_isClosed hAc.isClosed isClosed_Iic)
      inter_subset_left
  have htail : ∀ η > 0, ∀ᶠ K : ℕ in atTop, ∀ b ∈ M.A ∩ {b | M.V b ≤ M.U M.c +
      (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 (sSup M.A) ∂M.ν) -
        M.agentEU (payoffOnly t) a'},
      ∫ p in Prod.fst ⁻¹' Ioi (K : ℝ), (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤ η := by
    intro η hη
    have hT := aux_gen_tail_integral_tendsto hgβ
    filter_upwards [hT.eventually (Iio_mem_nhds hη)] with K hK b hbS
    have hK' : ∫ p in Prod.fst ⁻¹' Ioi (K : ℝ),
        (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 (sSup M.A) ∂M.ν < η := hK
    have e : ∀ F : ℝ × Y → ℝ, ∫ p, (Ioi (K : ℝ)).indicator (fun x => M.U (M.d + x) - M.U M.c) p.1 *
        F p ∂M.ν = ∫ p in Prod.fst ⁻¹' Ioi (K : ℝ), (M.U (M.d + p.1) - M.U M.c) * F p ∂M.ν := by
      intro F
      rw [← integral_indicator (measurable_fst measurableSet_Ioi)]
      congr 1
      ext p
      simp only [Set.indicator, mem_preimage]
      split_ifs <;> simp
    have hψm : Measurable (fun x => (Ioi (K : ℝ)).indicator (fun x => M.U (M.d + x) - M.U M.c) x) :=
      hgm.indicator measurableSet_Ioi
    have hψmono : MonotoneOn (fun x => (Ioi (K : ℝ)).indicator (fun x => M.U (M.d + x) - M.U M.c) x)
        {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u} := by
      intro x hx x' hx' hxx'
      simp only [Set.indicator, mem_Ioi]
      split_ifs with h1 h2 h2
      · exact hgmono hx hx' hxx'
      · exact absurd (lt_of_lt_of_le h1 hxx') h2
      · exact hg0 x' hx'
      · exact le_rfl
    have hψ0 : ∀ x ∈ {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u},
        0 ≤ (Ioi (K : ℝ)).indicator (fun x => M.U (M.d + x) - M.U M.c) x :=
      fun x hx => Set.indicator_apply_nonneg fun _ => hg0 x hx
    have hψint : Integrable (fun p : ℝ × Y =>
        (Ioi (K : ℝ)).indicator (fun x => M.U (M.d + x) - M.U M.c) p.1 *
          M.f p.1 p.2 (sSup M.A)) M.ν := by
      refine hgβ.mono' ((hψm.comp measurable_fst).aestronglyMeasurable.mul
        (hM.density _ hβA).1.aestronglyMeasurable) ?_
      filter_upwards [hS, hM.support _ hβA] with p hp hfp
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp, abs_of_nonneg (hψ0 _ hp)]
      refine mul_le_mul_of_nonneg_right ?_ hfp.le
      simp only [Set.indicator]
      split_ifs
      · exact le_rfl
      · exact hg0 _ hp
    have := (aux_gen_fosd_transfer_le hM hFa hA hbS.1 hβA (hAβ b hbS.1) hS hψm hψmono hψ0 hψint).2
    rw [e, e] at this
    linarith
  exact aux_gen_principal_integrable_of_secondBest_general hM hV hG hU hsb ht hmax hIR hg hgc hG₀
    le_rfl hVc htail

omit [MeasurableSpace Y] in
-- (Internal helper, not a book item.)
lemma aux_gen_exists_argmax_of_confined {W : ℝ → ℝ} {A Q : Set ℝ} (hQA : Q ⊆ A)
    (hQc : IsCompact Q) {a' : ℝ} (ha' : a' ∈ Q) (hW : ContinuousOn W Q)
    (hout : ∀ b ∈ A, b ∉ Q → W b < W a') :
    ∃ b ∈ Q, Rubinstein.Lecture03.IsArgmax W A b := by
  obtain ⟨b, hbQ, hbmax⟩ := hQc.exists_isMaxOn ⟨a', ha'⟩ hW
  refine ⟨b, hbQ, hQA hbQ, fun b' hb' => ?_⟩
  by_cases hb'Q : b' ∈ Q
  · exact isMaxOn_iff.1 hbmax b' hb'Q
  · have h1 := hout b' hb' hb'Q
    have h2 : W a' ≤ W b := isMaxOn_iff.1 hbmax a' ha'
    linarith

omit [MeasurableSpace Y] in
-- (Internal helper, not a book item.)
lemma aux_gen_accPt_Icc {l v b : ℝ} (hlv : l < v) (hb : b ∈ Icc l v) : AccPt b (𝓟 (Icc l v)) := by
  rw [accPt_principal_iff_nhdsWithin]
  rcases eq_or_lt_of_le hb.2 with h | h
  · subst h
    exact (right_nhdsWithin_Ioo_neBot hlv).mono (nhdsWithin_mono _ fun x hx =>
      ⟨⟨hx.1.le, hx.2.le⟩, ne_of_lt hx.2⟩)
  · exact (left_nhdsWithin_Ioo_neBot h).mono (nhdsWithin_mono _ fun x hx =>
      ⟨⟨hb.1.trans hx.1.le, hx.2.le⟩, ne_of_gt hx.1⟩)

-- (Internal helper, not a book item.)
lemma aux_gen_restrict_standing (hM : M.Standing) {Q : Set ℝ} (hQA : Q ⊆ M.A)
    (hacc : ∀ b ∈ Q, AccPt b (𝓟 Q)) : ({ M with A := Q } : SignalModel Y).Standing where
  agent_riskAverse := hM.agent_riskAverse
  principal_concave := hM.principal_concave
  density := fun b hb => hM.density b (hQA hb)
  support := fun b hb => hM.support b (hQA hb)
  derivs_wellDefined := fun b hb => ⟨hacc b hb, fun x y =>
    ⟨((hM.derivs_wellDefined b (hQA hb)).2 x y).1.mono hQA,
      ((hM.derivs_wellDefined b (hQA hb)).2 x y).2.mono hQA⟩⟩

-- (Internal helper, not a book item.)
lemma aux_gen_restrict_faNonpos (hFa : M.FaNonpos) {Q : Set ℝ} (hQA : Q ⊆ M.A) :
    ({ M with A := Q } : SignalModel Y).FaNonpos := fun b hb t => by
  obtain ⟨D, hD, hD0⟩ := hFa b (hQA hb) t
  exact ⟨D, hD.mono hQA, hD0⟩

-- (Internal helper, not a book item.)
lemma aux_gen_gU_facts (hM : M.Standing) :
    Measurable (fun x => M.U (M.d + x) - M.U M.c) ∧
    MonotoneOn (fun x => M.U (M.d + x) - M.U M.c)
      {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u} ∧
    ∀ x ∈ {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u},
      0 ≤ M.U (M.d + x) - M.U M.c := by
  refine ⟨((aux_continuous_U hM).comp (continuous_const.add continuous_id)).measurable.sub
    measurable_const, ?_, ?_⟩
  · intro x hx x' hx' hxx'
    have hUm := (aux_strictMonoOn_U hM hx'.2).monotoneOn
    have : M.U (M.d + x) ≤ M.U (M.d + x') :=
      hUm ⟨hx.1, by linarith⟩ ⟨hx'.1, le_refl _⟩ (by linarith)
    change M.U (M.d + x) - M.U M.c ≤ M.U (M.d + x') - M.U M.c
    linarith
  · intro x hx
    have hUm := (aux_strictMonoOn_U hM hx.2).monotoneOn
    have : M.U M.c ≤ M.U (M.d + x) := hUm ⟨le_refl _, hx.1⟩ ⟨hx.1, le_refl _⟩ hx.1
    linarith

-- (Internal helper, not a book item.)
lemma aux_gen_tail_le_of_le (hM : M.Standing) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hU : M.AgentMarginalUtilityNonneg) (hcd : ∀ᵐ p ∂M.ν, M.c ≤ M.d + p.1)
    {b β : ℝ} (hb : b ∈ M.A) (hβ : β ∈ M.A) (hle : b ≤ β)
    (hgβ : Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 β) M.ν)
    (K : ℝ) :
    ∫ p in Prod.fst ⁻¹' Ioi K, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤
      ∫ p in Prod.fst ⁻¹' Ioi K, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 β ∂M.ν := by
  obtain ⟨hgm, hgmono, hg0⟩ := aux_gen_gU_facts hM
  have hS : ∀ᵐ p ∂M.ν, p.1 ∈ {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u} := by
    filter_upwards [hcd, hU] with p h1 h2 using ⟨h1, h2⟩
  have e : ∀ F : ℝ × Y → ℝ, ∫ p, (Ioi K).indicator (fun x => M.U (M.d + x) - M.U M.c) p.1 *
      F p ∂M.ν = ∫ p in Prod.fst ⁻¹' Ioi K, (M.U (M.d + p.1) - M.U M.c) * F p ∂M.ν := by
    intro F
    rw [← integral_indicator (measurable_fst measurableSet_Ioi)]
    congr 1
    ext p
    simp only [Set.indicator, mem_preimage]
    split_ifs <;> simp
  have hψm : Measurable (fun x => (Ioi K).indicator (fun x => M.U (M.d + x) - M.U M.c) x) :=
    hgm.indicator measurableSet_Ioi
  have hψmono : MonotoneOn (fun x => (Ioi K).indicator (fun x => M.U (M.d + x) - M.U M.c) x)
      {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u} := by
    intro x hx x' hx' hxx'
    simp only [Set.indicator, mem_Ioi]
    split_ifs with h1 h2 h2
    · exact hgmono hx hx' hxx'
    · exact absurd (lt_of_lt_of_le h1 hxx') h2
    · exact hg0 x' hx'
    · exact le_rfl
  have hψ0 : ∀ x ∈ {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u},
      0 ≤ (Ioi K).indicator (fun x => M.U (M.d + x) - M.U M.c) x :=
    fun x hx => Set.indicator_apply_nonneg fun _ => hg0 x hx
  have hψint : Integrable (fun p : ℝ × Y =>
      (Ioi K).indicator (fun x => M.U (M.d + x) - M.U M.c) p.1 * M.f p.1 p.2 β) M.ν := by
    refine hgβ.mono' ((hψm.comp measurable_fst).aestronglyMeasurable.mul
      (hM.density _ hβ).1.aestronglyMeasurable) ?_
    filter_upwards [hS, hM.support _ hβ] with p hp hfp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp, abs_of_nonneg (hψ0 _ hp)]
    refine mul_le_mul_of_nonneg_right ?_ hfp.le
    simp only [Set.indicator]
    split_ifs
    · exact le_rfl
    · exact hg0 _ hp
  have := (aux_gen_fosd_transfer_le hM hFa hA hb hβ hle hS hψm hψmono hψ0 hψint).2
  rw [e, e] at this
  exact this

-- (Internal helper, not a book item.)
lemma aux_gen_steerPsi_le_take (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    ∀ᵐ p ∂M.ν, 0 ≤ auxGenSteerPsi M t ε K L p.1 ∧
      auxGenSteerPsi M t ε K L p.1 ≤ M.G (p.1 - M.c) - M.G (-M.d) := by
  have hae := aux_gen_steer_ae hM hG hU ht (K := K) hε hL
  have hkb := aux_gen_G_rule_bounds hM hG ht
  filter_upwards [hae, hkb] with p hp hk
  obtain ⟨h1, -⟩ := hp
  have hk0 : 0 ≤ M.G (p.1 - M.c) - M.G (-M.d) := by linarith [hk.1, hk.2]
  unfold auxGenSteerPsi
  split_ifs
  · refine ⟨h1, ?_⟩
    unfold auxGenBonus
    split_ifs
    · exact (min_le_left _ _).trans (by linarith [hk.2])
    · exact hk0
  · exact ⟨le_rfl, hk0⟩

-- (Internal helper, not a book item.)
lemma aux_gen_steerPsi_mono (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {ε ε' K K' L : ℝ} (hε' : 0 ≤ ε') (hεε : ε' ≤ ε) (hKK : K ≤ K') (hL : 0 ≤ L) :
    ∀ᵐ p ∂M.ν, auxGenSteerPsi M t ε K L p.1 ≤ auxGenSteerPsi M t ε' K' L p.1 := by
  have hae := aux_gen_steer_ae hM hG hU ht (K := K') hε' hL
  filter_upwards [hae] with p hp
  obtain ⟨h1, -⟩ := hp
  unfold auxGenSteerPsi
  by_cases hxK : p.1 ≤ K
  · have hxK' : p.1 ≤ K' := hxK.trans hKK
    rw [if_pos hxK, if_pos hxK']
    by_cases hroom : ε * L ≤ M.U (M.d + p.1) - M.U (t p.1)
    · have hroom' : ε' * L ≤ M.U (M.d + p.1) - M.U (t p.1) :=
        (mul_le_mul_of_nonneg_right hεε hL).trans hroom
      have e1 : auxGenBonus M t ε L p.1 = min (M.G (p.1 - t p.1) - M.G (-M.d)) L := if_pos hroom
      have e2 : auxGenBonus M t ε' L p.1 = min (M.G (p.1 - t p.1) - M.G (-M.d)) L :=
        if_pos hroom'
      rw [e1, e2]
    · have e1 : auxGenBonus M t ε L p.1 = 0 := if_neg hroom
      rw [e1]
      exact h1
  · rw [if_neg hxK]
    split_ifs
    · exact h1
    · exact le_rfl

-- (Internal helper, not a book item.)
lemma aux_gen_steerPsi_integrable (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    Integrable (fun p : ℝ × Y => auxGenSteerPsi M t ε K L p.1 * M.f p.1 p.2 b) M.ν := by
  obtain ⟨-, hψ⟩ := aux_gen_steer_aemeasurable hM hG hU ht hb hε hL
  have hae := aux_gen_steer_ae hM hG hU ht (K := K) hε hL
  refine (hM.density b hb).1.bdd_mul hψ.aestronglyMeasurable (c := L) ?_
  filter_upwards [hae] with p hp
  obtain ⟨h1, h2, -⟩ := hp
  rw [Real.norm_eq_abs]
  unfold auxGenSteerPsi
  split_ifs
  · rw [abs_of_nonneg h1]; exact h2
  · simpa using hL

-- (Internal helper, not a book item.)
lemma aux_gen_steerPsi_integral_le_light (hM : M.Standing) (hFa : M.FaNonpos)
    (hA : IsPreconnected M.A) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) {l : ℝ} (hl : l ∈ M.A)
    (hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 l) M.ν)
    {b : ℝ} (hb : b ∈ M.A) (hbl : b ≤ l) :
    ∫ p, auxGenSteerPsi M t ε K L p.1 * M.f p.1 p.2 b ∂M.ν ≤
      ∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν := by
  have hcd : ∀ᵐ p ∂M.ν, M.c ≤ M.d + p.1 :=
    (ht.1 : ∀ᵐ p ∂M.ν, payoffOnly t p.1 p.2 ∈ Icc M.c (M.d + p.1)).mono
      fun p hp => hp.1.trans hp.2
  have hS : ∀ᵐ p ∂M.ν, p.1 ∈
      {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - u)} := by
    filter_upwards [hcd, hG] with p h1 h2 using ⟨h1, h2⟩
  have hGle : ∀ {x x' : ℝ},
      x ∈ {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - u)} →
      x' ∈ {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - u)} →
      x ≤ x' → M.G (x - M.c) ≤ M.G (x' - M.c) := by
    intro x x' hx hx' hxx'
    have hGm := aux_strictMonoOn_G hM (lo := -M.d) (hi := x' - M.c) (fun z hz => by
      have := hx'.2 (x' - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
    exact hGm.monotoneOn ⟨by linarith [hx.1], by linarith⟩ ⟨by linarith [hx'.1], le_refl _⟩
      (by linarith)
  have hψmono : MonotoneOn (fun x => M.G (x - M.c) - M.G (-M.d))
      {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - u)} :=
    fun x hx x' hx' hxx' => by
      change M.G (x - M.c) - M.G (-M.d) ≤ M.G (x' - M.c) - M.G (-M.d)
      linarith [hGle hx hx' hxx']
  have hψ0 : ∀ x ∈ {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - u)},
      0 ≤ M.G (x - M.c) - M.G (-M.d) := fun x hx => by
    have hGm := aux_strictMonoOn_G hM (lo := -M.d) (hi := x - M.c) (fun z hz => by
      have := hx.2 (x - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
    have := hGm.monotoneOn ⟨le_refl _, by linarith [hx.1]⟩ ⟨by linarith [hx.1], le_refl _⟩
      (by linarith [hx.1])
    linarith
  have hψm : Measurable (fun x => M.G (x - M.c) - M.G (-M.d)) :=
    ((aux_continuous_G hM).comp (continuous_id.sub continuous_const)).measurable.sub
      measurable_const
  have hint : Integrable (fun p : ℝ × Y => (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l) M.ν :=
    (hlight.sub ((hM.density l hl).1.const_mul (M.G (-M.d)))).congr
      (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
  obtain ⟨hintb, hle⟩ := aux_gen_fosd_transfer_le hM hFa hA hb hl hbl hS hψm hψmono hψ0 hint
  have hψi := aux_gen_steerPsi_integrable hM hG hU ht hb (K := K) hε hL
  have h20 := aux_gen_steerPsi_le_take hM hG hU ht (K := K) hε hL
  refine le_trans (integral_mono_ae hψi hintb ?_) hle
  filter_upwards [h20, hM.support b hb] with p hp hfp
  exact mul_le_mul_of_nonneg_right hp.2 hfp.le

-- (Internal helper, not a book item.)
lemma aux_gen_steer_le_firstBest (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) :
    M.agentEU (payoffOnly (auxGenSteer M t ε K L)) b ≤
      (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) + M.U M.c - M.V b := by
  obtain ⟨hcls, hrm, hrb⟩ := aux_gen_steer_inClass hM hG hU ht hb hε hL hg
  have hri : Integrable
      (fun p : ℝ × Y => M.U (auxGenSteer M t ε K L p.1) * M.f p.1 p.2 b) M.ν := hcls.2 b hb
  have hW : M.agentEU (payoffOnly (auxGenSteer M t ε K L)) b =
      (∫ p, M.U (auxGenSteer M t ε K L p.1) * M.f p.1 p.2 b ∂M.ν) - M.V b :=
    aux_gen_agentEU_eq hM hb hri
  rw [hW]
  have hdint : Integrable (fun p : ℝ × Y => M.U (M.d + p.1) * M.f p.1 p.2 b) M.ν :=
    (((hM.density b hb).1.const_mul (M.U M.c)).add (hg b hb)).congr
      (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
  have h1 : (∫ p, M.U (auxGenSteer M t ε K L p.1) * M.f p.1 p.2 b ∂M.ν) ≤
      ∫ p, M.U (M.d + p.1) * M.f p.1 p.2 b ∂M.ν :=
    integral_mono_ae hri hdint (by
      filter_upwards [hrb, hM.support b hb] with p hp hfp
      exact mul_le_mul_of_nonneg_right hp.2.2 hfp.le)
  have h2 : ∫ p, M.U (M.d + p.1) * M.f p.1 p.2 b ∂M.ν =
      M.U M.c + ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν := by
    have : ∫ p, M.U (M.d + p.1) * M.f p.1 p.2 b ∂M.ν =
        ∫ p, (M.U M.c * M.f p.1 p.2 b + (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) ∂M.ν := by
      congr 1
      ext p
      ring
    rw [this, integral_add ((hM.density b hb).1.const_mul _) (hg b hb), integral_const_mul,
      (hM.density b hb).2, mul_one]
  linarith

-- (Internal helper, not a book item.)
lemma aux_gen_steer_continuousOn_Icc (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    (hFa : M.FaNonpos) (hA : IsPreconnected M.A) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν)
    {l v : ℝ} (hl : l ∈ M.A) (hv : v ∈ M.A) (hlv : l < v) :
    ContinuousOn (M.agentEU (payoffOnly (auxGenSteer M t ε K L))) (Icc l v) := by
  have hQA : Icc l v ⊆ M.A := hA.Icc_subset hl hv
  have hM' : ({ M with A := Icc l v } : SignalModel Y).Standing :=
    aux_gen_restrict_standing hM hQA fun b hb => aux_gen_accPt_Icc hlv hb
  have hFa' : ({ M with A := Icc l v } : SignalModel Y).FaNonpos :=
    aux_gen_restrict_faNonpos hFa hQA
  obtain ⟨hgm, hgmono, hg0⟩ := aux_gen_gU_facts hM
  have hS : ∀ᵐ p ∂M.ν, p.1 ∈ {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u} := by
    filter_upwards [ht.1, hU] with p h1 h2
    have h1' : t p.1 ∈ Icc M.c (M.d + p.1) := h1
    exact ⟨h1'.1.trans h1'.2, h2⟩
  have hgc : ∀ b₀ ∈ Icc l v, ContinuousWithinAt
      (fun b => ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) (Icc l v) b₀ :=
    fun b₀ hb₀ => aux_gen_truncation_continuousWithinAt (M := { M with A := Icc l v }) hM' hFa'
      isPreconnected_Icc ⟨hlv.le, le_rfl⟩ (fun b hb => hb.2) hS hgm hgmono hg0 (hg v hv) hb₀
  obtain ⟨hcls, hrm, hrb⟩ := aux_gen_steer_inClass hM hG hU ht hl hε hL hg
  have key : ∀ b' ∈ Icc l v, M.agentEU (payoffOnly (auxGenSteer M t ε K L)) b' =
      M.U M.c + (∫ p, (M.U (auxGenSteer M t ε K L p.1) - M.U M.c) * M.f p.1 p.2 b' ∂M.ν) -
        M.V b' := by
    intro b' hb'
    have hb'A := hQA hb'
    have hri : Integrable
        (fun p : ℝ × Y => M.U (auxGenSteer M t ε K L p.1) * M.f p.1 p.2 b') M.ν :=
      hcls.2 b' hb'A
    have hW : M.agentEU (payoffOnly (auxGenSteer M t ε K L)) b' =
        (∫ p, M.U (auxGenSteer M t ε K L p.1) * M.f p.1 p.2 b' ∂M.ν) - M.V b' :=
      aux_gen_agentEU_eq hM hb'A hri
    rw [hW]
    have : ∫ p, M.U (auxGenSteer M t ε K L p.1) * M.f p.1 p.2 b' ∂M.ν =
        ∫ p, (M.U M.c * M.f p.1 p.2 b' +
          (M.U (auxGenSteer M t ε K L p.1) - M.U M.c) * M.f p.1 p.2 b') ∂M.ν := by
      congr 1
      ext p
      ring
    have hi : Integrable
        (fun p : ℝ × Y => (M.U (auxGenSteer M t ε K L p.1) - M.U M.c) * M.f p.1 p.2 b') M.ν :=
      (hri.sub ((hM.density b' hb'A).1.const_mul _)).congr
        (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
    rw [this, integral_add ((hM.density b' hb'A).1.const_mul _) hi, integral_const_mul,
      (hM.density b' hb'A).2, mul_one]
  intro b hb
  have hbA := hQA hb
  have hc1 : ContinuousWithinAt
      (fun b => ∫ p, (M.U (auxGenSteer M t ε K L p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν)
      (Icc l v) b :=
    aux_gen_integral_continuousWithinAt_of_dominated (M := { M with A := Icc l v }) hM' hb
      (hrm.sub aestronglyMeasurable_const) (by
        filter_upwards [hrb] with p hp
        rw [abs_of_nonneg (by linarith [hp.1, hp.2.1])]
        linarith [hp.2.2]) (fun b hb => hg b (hQA hb)) (hgc b hb)
  have hc2 : ContinuousWithinAt M.V (Icc l v) b := ((hV b hbA).1.continuousWithinAt).mono hQA
  refine ((continuousWithinAt_const.add hc1).sub hc2).congr_of_eventuallyEq ?_ (key b hb)
  filter_upwards [self_mem_nhdsWithin] with b' hb' using key b' hb'

-- (Internal helper, not a book item.)
lemma aux_gen_steer_gain_room (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) :
    ∫ p, (M.U (auxGenSteer M t ε K L p.1) - M.U (t p.1)) * M.f p.1 p.2 b ∂M.ν ≤
      ε * ∫ p, auxGenSteerPsi M t ε K L p.1 * M.f p.1 p.2 b ∂M.ν +
        ∫ p in Prod.fst ⁻¹' Ioi K, (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b ∂M.ν := by
  obtain ⟨hcls, -, -⟩ := aux_gen_steer_inClass hM hG hU ht hb hε hL hg
  have hae := aux_gen_steer_ae hM hG hU ht (K := K) hε hL
  have hfb := (hM.density b hb).1
  have hUri : Integrable
      (fun p : ℝ × Y => M.U (auxGenSteer M t ε K L p.1) * M.f p.1 p.2 b) M.ν := hcls.2 b hb
  have hUti : Integrable (fun p : ℝ × Y => M.U (t p.1) * M.f p.1 p.2 b) M.ν := ht.2 b hb
  have hdiff : Integrable
      (fun p : ℝ × Y => (M.U (auxGenSteer M t ε K L p.1) - M.U (t p.1)) * M.f p.1 p.2 b) M.ν :=
    (hUri.sub hUti).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
  have hψi := aux_gen_steerPsi_integrable hM hG hU ht hb (K := K) hε hL
  have hS : MeasurableSet (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)) :=
    measurable_fst measurableSet_Ioi
  have hroomi : Integrable
      (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b) M.ν :=
    ((hg b hb).sub (hUti.sub (hfb.const_mul (M.U M.c)))).congr
      (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
  have hind : Integrable ((Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)).indicator
      (fun p => (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b)) M.ν := hroomi.indicator hS
  have e : ε * ∫ p, auxGenSteerPsi M t ε K L p.1 * M.f p.1 p.2 b ∂M.ν +
      ∫ p in Prod.fst ⁻¹' Ioi K, (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b ∂M.ν =
      ∫ p, (ε * (auxGenSteerPsi M t ε K L p.1 * M.f p.1 p.2 b) +
        (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)).indicator
          (fun p => (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b) p) ∂M.ν := by
    rw [integral_add (hψi.const_mul ε) hind, integral_const_mul, integral_indicator hS]
  rw [e]
  refine integral_mono_ae hdiff ((hψi.const_mul ε).add hind) ?_
  filter_upwards [hae] with p hp
  obtain ⟨-, -, -, -, -, h6, -⟩ := hp
  rw [h6]
  unfold auxGenSteerPsi
  by_cases hxK : p.1 ≤ K
  · have hnot : p ∉ (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)) := fun h =>
      (not_lt.2 hxK) (by simpa using h)
    rw [Set.indicator_of_notMem hnot, if_pos hxK, if_pos hxK]
    have : (M.U (t p.1) + ε * auxGenBonus M t ε L p.1 - M.U (t p.1)) * M.f p.1 p.2 b =
        ε * (auxGenBonus M t ε L p.1 * M.f p.1 p.2 b) := by ring
    rw [this, add_zero]
  · have hmem : p ∈ (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)) := by simpa using not_le.1 hxK
    rw [Set.indicator_of_mem hmem, if_neg hxK, if_neg hxK, zero_mul, mul_zero, zero_add]

-- (Internal helper, not a book item.)
theorem aux_gen_principal_integrable_of_secondBest_core (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {s : ℝ → ℝ} {a : ℝ} (hsb : M.IsSecondBest s a)
    {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t)) {a' : ℝ}
    (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t)) M.A a')
    (hIR : M.Hbar ≤ M.agentEU (payoffOnly t) a')
    {l : ℝ} (hl : l ∈ M.A) (hla : l < a')
    (hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 l) M.ν)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν)
    {v : ℝ} (hv : v ∈ M.A) (hav : a' ≤ v) {L : ℕ}
    (hL1 : M.principalEU (payoffOnly s) a - M.G (-M.d) + 1 <
      ∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν)
    (hL2 : (∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν) + 3 <
      ∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν)
    {εmax Kmin : ℝ} (hεmax : 0 < εmax)
    (hhigh : ∀ ε' K' : ℝ, 0 < ε' → ε' ≤ εmax → Kmin ≤ K' → ∀ b ∈ M.A, v < b →
      M.agentEU (payoffOnly (auxGenSteer M t ε' K' L)) b <
        M.agentEU (payoffOnly (auxGenSteer M t ε' K' L)) a') :
    False := by
  have ha' : a' ∈ M.A := hmax.1
  have hlv : l < v := hla.trans_le hav
  have hQA : Icc l v ⊆ M.A := hA.Icc_subset hl hv
  have ha'Q : a' ∈ Icc l v := ⟨hla.le, hav⟩
  have hcd : ∀ᵐ p ∂M.ν, M.c ≤ M.d + p.1 :=
    (ht.1 : ∀ᵐ p ∂M.ν, payoffOnly t p.1 p.2 ∈ Icc M.c (M.d + p.1)).mono
      fun p hp => hp.1.trans hp.2
  have hfa := (hM.density a' ha').1
  have hf0 : ∀ b ∈ M.A, 0 ≤ᵐ[M.ν] fun p : ℝ × Y => M.f p.1 p.2 b := fun b hb =>
    (hM.support b hb).mono fun p hp => hp.le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  -- the standard sequences fix a level (ε₀, K₀) at which the bonus at a' is already large
  have hε0t : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hε00 : ∀ n : ℕ, (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hK0 : ∀ x : ℝ, ∀ᶠ n : ℕ in atTop, x ≤ (n : ℝ) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge x
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans (Nat.cast_le.2 hn)
  have hlim0 := aux_gen_steer_tendsto hM hG hU ht (ε := fun n : ℕ => 1 / ((n : ℝ) + 1))
    (K := fun n : ℕ => (n : ℝ)) hL0 hε00 hε0t hK0
  have hψm0 : ∀ n : ℕ, AEStronglyMeasurable
      (fun p : ℝ × Y => auxGenSteerPsi M t (1 / ((n : ℝ) + 1)) n L p.1) M.ν := fun n =>
    (aux_gen_steer_aemeasurable hM hG hU ht ha' (K := (n : ℝ)) (L := (L : ℝ))
      (hε00 n) hL0).2.aestronglyMeasurable
  have hψb0 : ∀ n : ℕ, ∀ᵐ p ∂M.ν, |auxGenSteerPsi M t (1 / ((n : ℝ) + 1)) n L p.1| ≤ L := by
    intro n
    filter_upwards [aux_gen_steer_ae hM hG hU ht (K := (n : ℝ)) (L := (L : ℝ)) (hε00 n) hL0]
      with p hp
    unfold auxGenSteerPsi
    split_ifs
    · rw [abs_of_nonneg hp.1]; exact hp.2.1
    · simp
  have hB0 : Tendsto (fun n : ℕ => ∫ p, auxGenSteerPsi M t (1 / ((n : ℝ) + 1)) n L p.1 *
      M.f p.1 p.2 a' ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν)) :=
    aux_gen_tendsto_integral_moving (fun _ => hfa) hfa (fun _ => hf0 a' ha') (fun _ => rfl)
      (Eventually.of_forall fun p => tendsto_const_nhds) hψm0 hψb0 (hlim0.mono fun p hp => hp.1)
  obtain ⟨n₀, hn₀⟩ := (hB0.eventually_const_lt (show
    (∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν) + 2 <
      ∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν by
        linarith)).exists
  obtain ⟨ε₀, hε₀pos, hn₀⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν) + 2 <
        ∫ p, auxGenSteerPsi M t ε₀ n₀ L p.1 * M.f p.1 p.2 a' ∂M.ν :=
    ⟨_, by positivity, hn₀⟩
  -- the sequences
  obtain ⟨ε, hεpos, hεle₀, hεleM, hεle1, hεt⟩ : ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧
      (∀ n, ε n ≤ ε₀) ∧ (∀ n, ε n ≤ εmax) ∧ (∀ n, ε n ≤ 1) ∧ Tendsto ε atTop (𝓝 0) := by
    refine ⟨fun n => min (min ε₀ εmax) (1 / ((n : ℝ) + 1)),
      fun n => lt_min (lt_min hε₀pos hεmax) (by positivity),
      fun n => (min_le_left _ _).trans (min_le_left _ _),
      fun n => (min_le_left _ _).trans (min_le_right _ _),
      fun n => (min_le_right _ _).trans ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · have := (tendsto_const_nhds (x := min ε₀ εmax)).min hε0t
      rwa [min_eq_right (lt_min hε₀pos hεmax).le] at this
  have hε0 : ∀ n, 0 ≤ ε n := fun n => (hεpos n).le
  have hT := aux_gen_tail_integral_tendsto (hg v hv)
  obtain ⟨NK, hNK⟩ := exists_nat_ge Kmin
  have hKex : ∀ n : ℕ, ∃ K : ℕ, n ≤ K ∧ n₀ ≤ K ∧ Kmin ≤ (K : ℝ) ∧
      ∫ p in Prod.fst ⁻¹' Ioi (K : ℝ), (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 v ∂M.ν ≤
        ε n * ε n := by
    intro n
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hT.eventually (Iio_mem_nhds (mul_pos (hεpos n) (hεpos n))))
    refine ⟨max N (max n (max n₀ NK)), (le_max_left _ _).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _), ?_,
      (hN _ (le_max_left _ _)).le⟩
    exact hNK.trans (Nat.cast_le.2 (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)))
  choose K hKn hKn₀ hKmin hKtail using hKex
  -- uniform tails on the actions below v, by first-order stochastic dominance from v
  have hUtail : ∀ n, ∀ b ∈ M.A, b ≤ v →
      ∫ p in Prod.fst ⁻¹' Ioi ((K n : ℕ) : ℝ), (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤
        ε n * ε n := fun n b hb hbv =>
    (aux_gen_tail_le_of_le hM hFa hA hU hcd hb hv hbv (hg v hv) _).trans (hKtail n)
  -- the deterrence level is kept at every n: ψ is monotone in (ε, K)
  have hψa' : ∀ n, (∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν) + 2 <
      ∫ p, auxGenSteerPsi M t (ε n) (K n) L p.1 * M.f p.1 p.2 a' ∂M.ν := by
    intro n
    refine lt_of_lt_of_le hn₀ (integral_mono_ae ?_ ?_ ?_)
    · exact aux_gen_steerPsi_integrable hM hG hU ht ha' (K := (n₀ : ℝ)) hε₀pos.le hL0
    · exact aux_gen_steerPsi_integrable hM hG hU ht ha' (K := (K n : ℝ)) (hε0 n) hL0
    · have hmono := aux_gen_steerPsi_mono hM hG hU ht (ε := ε₀) (ε' := ε n) (K := (n₀ : ℝ))
        (K' := (K n : ℝ)) (L := (L : ℝ)) (hε0 n) (hεle₀ n) (Nat.cast_le.2 (hKn₀ n)) hL0
      filter_upwards [hmono, hf0 a' ha'] with p hp hfp
      exact mul_le_mul_of_nonneg_right hp hfp
  have hcls := fun n => aux_gen_steer_inClass hM hG hU ht ha' (K := (K n : ℝ))
    (L := (L : ℝ)) (hε0 n) hL0 hg
  have hgain := fun n (b' : ℝ) (hb' : b' ∈ M.A) =>
    aux_gen_steer_gain_bounds hM hG hU ht hb' (K := (K n : ℝ)) (L := (L : ℝ)) (hε0 n)
      hL0 hg
  have hae := fun n => aux_gen_steer_ae hM hG hU ht (K := (K n : ℝ)) (L := (L : ℝ)) (hε0 n) hL0
  have hψ0 : ∀ n, ∀ b' ∈ M.A,
      0 ≤ ∫ p, auxGenSteerPsi M t (ε n) (K n) L p.1 * M.f p.1 p.2 b' ∂M.ν := by
    intro n b' hb'
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae n, hf0 b' hb'] with p hp hfp
    refine mul_nonneg ?_ hfp
    unfold auxGenSteerPsi
    split_ifs
    · exact hp.1
    · exact le_rfl
  have hWta' : ∀ n, M.agentEU (payoffOnly t) a' ≤
      M.agentEU (payoffOnly (auxGenSteer M t (ε n) (K n) L)) a' := by
    intro n
    obtain ⟨h1, h2, -⟩ := hgain n a' ha'
    have := mul_nonneg (hε0 n) (hψ0 n a' ha')
    linarith
  -- the bottom is deterred by the steering bonus itself: below the light action l the bonus is
  -- worth at most Λ_l, while at a' it is worth more than Λ_l + 2
  have hlow : ∀ n, ∀ b ∈ M.A, b < l →
      M.agentEU (payoffOnly (auxGenSteer M t (ε n) (K n) L)) b <
        M.agentEU (payoffOnly (auxGenSteer M t (ε n) (K n) L)) a' := by
    intro n b hb hbl
    obtain ⟨e1, l1, -⟩ := hgain n a' ha'
    obtain ⟨e2, -, u2⟩ := hgain n b hb
    have hΨb := aux_gen_steerPsi_integral_le_light hM hFa hA hG hU ht (K := (K n : ℝ))
      (hε0 n) hL0 hl hlight hb hbl.le
    have htb := hUtail n b hb (hbl.le.trans (hla.le.trans hav))
    have hargt := hmax.2 b hb
    have h1 := mul_lt_mul_of_pos_left (hψa' n) (hεpos n)
    have h2 : ε n * ε n ≤ ε n * 1 := mul_le_mul_of_nonneg_left (hεle1 n) (hε0 n)
    have h3 : ε n * ∫ p, auxGenSteerPsi M t (ε n) (K n) L p.1 * M.f p.1 p.2 b ∂M.ν ≤
        ε n * ∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν :=
      mul_le_mul_of_nonneg_left hΨb (hε0 n)
    have hεn := hεpos n
    rw [mul_add] at h1
    rw [e1, e2]
    linarith
  -- the top is deterred by the hypothesis, at every admissible (ε, K)
  have hhigh' : ∀ n, ∀ b ∈ M.A, v < b →
      M.agentEU (payoffOnly (auxGenSteer M t (ε n) (K n) L)) b <
        M.agentEU (payoffOnly (auxGenSteer M t (ε n) (K n) L)) a' :=
    fun n b hb hvb => hhigh (ε n) (K n) (hεpos n) (hεleM n) (hKmin n) b hb hvb
  have hout : ∀ n, ∀ b ∈ M.A, b ∉ Icc l v →
      M.agentEU (payoffOnly (auxGenSteer M t (ε n) (K n) L)) b <
        M.agentEU (payoffOnly (auxGenSteer M t (ε n) (K n) L)) a' := by
    intro n b hb hbQ
    rw [mem_Icc, not_and_or, not_le, not_le] at hbQ
    rcases hbQ with h | h
    · exact hlow n b hb h
    · exact hhigh' n b hb h
  have hcont : ∀ n,
      ContinuousOn (M.agentEU (payoffOnly (auxGenSteer M t (ε n) (K n) L))) (Icc l v) :=
    fun n => aux_gen_steer_continuousOn_Icc hM hV hFa hA hG hU ht (K := (K n : ℝ))
      (L := (L : ℝ)) (hε0 n) hL0 hg hl hv hlv
  have hbex : ∀ n : ℕ, ∃ b ∈ Icc l v,
      Rubinstein.Lecture03.IsArgmax
        (M.agentEU (payoffOnly (auxGenSteer M t (ε n) (K n) L))) M.A b :=
    fun n => aux_gen_exists_argmax_of_confined hQA isCompact_Icc ha'Q (hcont n) (hout n)
  choose b hbQ hbarg using hbex
  have hbA : ∀ n, b n ∈ M.A := fun n => hQA (hbQ n)
  have hfeas : ∀ n, M.IsFeasible (payoffOnly (auxGenSteer M t (ε n) (K n) L)) (b n) := by
    intro n
    refine ⟨(hcls n).1, aux_gen_steer_G_integrable hM hG hU ht (hbA n) (K := (K n : ℝ))
      (hε0 n) hL0, ?_, hbarg n⟩
    have := (hbarg n).2 a' ha'
    linarith [hWta' n, hIR]
  have hP := fun n => hsb.2 _ _ (hfeas n)
  have hsteer : ∀ n, ∫ p, auxGenSteerPsi M t (ε n) (K n) L p.1 * M.f p.1 p.2 a' ∂M.ν ≤
      (∫ p, auxGenSteerPsi M t (ε n) (K n) L p.1 * M.f p.1 p.2 (b n) ∂M.ν) + ε n := by
    intro n
    obtain ⟨e1, l1, -⟩ := hgain n a' ha'
    obtain ⟨e2, -, u2⟩ := hgain n (b n) (hbA n)
    have hargb := (hbarg n).2 a' ha'
    have hargt := hmax.2 (b n) (hbA n)
    have htail' := hUtail n (b n) (hbA n) (hbQ n).2
    have key : ε n * ∫ p, auxGenSteerPsi M t (ε n) (K n) L p.1 * M.f p.1 p.2 a' ∂M.ν ≤
        ε n * ((∫ p, auxGenSteerPsi M t (ε n) (K n) L p.1 * M.f p.1 p.2 (b n) ∂M.ν) +
          ε n) := by
      rw [mul_add]
      linarith
    exact le_of_mul_le_mul_left key (hεpos n)
  obtain ⟨bb, hbbQ, φ, hφ, hφlim⟩ := isCompact_Icc.tendsto_subseq hbQ
  have hbbA : bb ∈ M.A := hQA hbbQ
  have hdens : ∀ p : ℝ × Y,
      Tendsto (fun j => M.f p.1 p.2 (b (φ j))) atTop (𝓝 (M.f p.1 p.2 bb)) := fun p =>
    (((hM.derivs_wellDefined bb hbbA).2 p.1 p.2).1.continuousWithinAt.tendsto).comp
      (tendsto_nhdsWithin_iff.2 ⟨hφlim, Eventually.of_forall fun j => hbA (φ j)⟩)
  have hεφ : Tendsto (fun j => ε (φ j)) atTop (𝓝 0) := hεt.comp hφ.tendsto_atTop
  have hKφ : ∀ x : ℝ, ∀ᶠ j in atTop, x ≤ ((K (φ j) : ℕ) : ℝ) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge x
    filter_upwards [eventually_ge_atTop N] with j hj
    have h1 : N ≤ K (φ j) := hj.trans ((hφ.id_le j).trans (hKn (φ j)))
    exact hN.trans (Nat.cast_le.2 h1)
  have hlim := aux_gen_steer_tendsto hM hG hU ht (ε := fun j => ε (φ j))
    (K := fun j => ((K (φ j) : ℕ) : ℝ)) hL0 (fun j => hε0 (φ j)) hεφ hKφ
  have hFint : ∀ j, Integrable (fun p : ℝ × Y => M.f p.1 p.2 (b (φ j))) M.ν := fun j =>
    (hM.density _ (hbA (φ j))).1
  have hF0 : ∀ j, ∀ᵐ p ∂M.ν, 0 ≤ M.f p.1 p.2 (b (φ j)) := fun j => hf0 _ (hbA (φ j))
  have hFint' : ∀ j, ∫ p, M.f p.1 p.2 (b (φ j)) ∂M.ν = ∫ p, M.f p.1 p.2 bb ∂M.ν := by
    intro j
    rw [(hM.density _ (hbA (φ j))).2, (hM.density bb hbbA).2]
  have hψm : ∀ j, AEStronglyMeasurable
      (fun p : ℝ × Y => auxGenSteerPsi M t (ε (φ j)) (K (φ j)) L p.1) M.ν := fun j =>
    (aux_gen_steer_aemeasurable hM hG hU ht ha' (K := (K (φ j) : ℝ)) (L := (L : ℝ))
      (hε0 (φ j)) hL0).2.aestronglyMeasurable
  have hψb : ∀ j, ∀ᵐ p ∂M.ν, |auxGenSteerPsi M t (ε (φ j)) (K (φ j)) L p.1| ≤ L := by
    intro j
    filter_upwards [hae (φ j)] with p hp
    unfold auxGenSteerPsi
    split_ifs
    · rw [abs_of_nonneg hp.1]; exact hp.2.1
    · simp
  have hA' : Tendsto (fun j => ∫ p, auxGenSteerPsi M t (ε (φ j)) (K (φ j)) L p.1 *
      M.f p.1 p.2 (b (φ j)) ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν)) :=
    aux_gen_tendsto_integral_moving hFint (hM.density bb hbbA).1 hF0 hFint'
      (Eventually.of_forall hdens) hψm hψb (hlim.mono fun p hp => hp.1)
  have hB' : Tendsto (fun j => ∫ p, auxGenSteerPsi M t (ε (φ j)) (K (φ j)) L p.1 *
      M.f p.1 p.2 a' ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν)) :=
    aux_gen_tendsto_integral_moving (fun _ => hfa) hfa (fun _ => hf0 a' ha') (fun _ => rfl)
      (Eventually.of_forall fun p => tendsto_const_nhds) hψm hψb (hlim.mono fun p hp => hp.1)
  have hκm : ∀ j, AEStronglyMeasurable (fun p : ℝ × Y =>
      min (M.G (p.1 - auxGenSteer M t (ε (φ j)) (K (φ j)) L p.1) - M.G (-M.d))
        (L : ℝ)) M.ν := by
    intro j
    obtain ⟨hr, -⟩ := aux_gen_steer_aemeasurable hM hG hU ht ha' (K := (K (φ j) : ℝ))
      (L := (L : ℝ)) (hε0 (φ j)) hL0
    exact ((((aux_continuous_G hM).comp_aestronglyMeasurable
      (measurable_fst.aemeasurable.sub hr).aestronglyMeasurable).aemeasurable.sub
        aemeasurable_const).min aemeasurable_const).aestronglyMeasurable
  have hκb : ∀ j, ∀ᵐ p ∂M.ν,
      |min (M.G (p.1 - auxGenSteer M t (ε (φ j)) (K (φ j)) L p.1) - M.G (-M.d))
        (L : ℝ)| ≤ L := by
    intro j
    filter_upwards [hae (φ j)] with p hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hp
    rw [abs_of_nonneg (le_min h11 hL0)]
    exact min_le_right _ _
  have hC' : Tendsto (fun j => ∫ p,
      min (M.G (p.1 - auxGenSteer M t (ε (φ j)) (K (φ j)) L p.1) - M.G (-M.d)) (L : ℝ) *
        M.f p.1 p.2 (b (φ j)) ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν)) :=
    aux_gen_tendsto_integral_moving hFint (hM.density bb hbbA).1 hF0 hFint'
      (Eventually.of_forall hdens) hκm hκb (hlim.mono fun p hp => hp.2)
  have hΨle : (∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν) ≤
      ∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν := by
    have := le_of_tendsto_of_tendsto' hB' (hA'.add hεφ) fun j => hsteer (φ j)
    rwa [add_zero] at this
  have hev := hC'.eventually_const_lt (show
    (∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν) - 1 <
      ∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν by linarith)
  obtain ⟨j, hj⟩ := hev.exists
  have hPge := aux_gen_steer_principal_ge hM hG hU ht (hbA (φ j)) (K := (K (φ j) : ℝ))
    (L := (L : ℝ)) (hε0 (φ j)) hL0
  have hPj := hP (φ j)
  linarith

-- (Internal helper, not a book item.)
lemma aux_gen_steer_agentEU_ge (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) :
    M.agentEU (payoffOnly t) b ≤ M.agentEU (payoffOnly (auxGenSteer M t ε K L)) b := by
  obtain ⟨e1, l1, -⟩ := aux_gen_steer_gain_bounds hM hG hU ht hb hε hL hg
  have hf0 : ∀ᵐ p ∂M.ν, 0 ≤ M.f p.1 p.2 b := (hM.support b hb).mono fun p hp => hp.le
  have hψ0 : 0 ≤ ∫ p, auxGenSteerPsi M t ε K L p.1 * M.f p.1 p.2 b ∂M.ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [aux_gen_steerPsi_le_take hM hG hU ht (K := K) hε hL, hf0] with p hp hfp
    exact mul_nonneg hp.1 hfp
  have := mul_nonneg hε hψ0
  linarith

-- (Internal helper, not a book item.)
lemma aux_gen_steerPsi_integral_le (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    ∫ p, auxGenSteerPsi M t ε K L p.1 * M.f p.1 p.2 b ∂M.ν ≤ L := by
  have := integral_mono_ae (aux_gen_steerPsi_integrable hM hG hU ht hb (K := K) hε hL)
    ((hM.density b hb).1.const_mul L) (by
      filter_upwards [aux_gen_steer_ae hM hG hU ht (K := K) hε hL, hM.support b hb] with p hp hfp
      obtain ⟨-, h2, -⟩ := hp
      refine mul_le_mul_of_nonneg_right ?_ hfp.le
      unfold auxGenSteerPsi
      split_ifs
      · exact h2
      · exact hL)
  rwa [integral_const_mul, (hM.density b hb).2, mul_one] at this

-- (Internal helper, not a book item.)
lemma aux_gen_truncation_level_of_heavy (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t))
    {a' : ℝ} (ha' : a' ∈ M.A)
    (hnot : ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - t p.1) * M.f p.1 p.2 a') M.ν) (B : ℝ) :
    ∃ L : ℕ, B < ∫ p, min (M.G (p.1 - t p.1) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν := by
  have hfa := (hM.density a' ha').1
  have hf0 : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => M.f p.1 p.2 a' :=
    (hM.support a' ha').mono fun p hp => hp.le
  have hkb := aux_gen_G_rule_bounds hM hG ht
  have hk0 : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => M.G (p.1 - t p.1) - M.G (-M.d) :=
    hkb.mono fun p hp => by
      change (0 : ℝ) ≤ M.G (p.1 - t p.1) - M.G (-M.d)
      linarith [hp.1]
  have hkm : AEStronglyMeasurable (fun p : ℝ × Y => M.G (p.1 - t p.1) - M.G (-M.d)) M.ν :=
    ((aux_continuous_G hM).comp_aestronglyMeasurable
      (measurable_fst.aemeasurable.sub
        (aux_gen_aemeasurable_rule hM hU (σ := payoffOnly t) ht ha')).aestronglyMeasurable).sub
      aestronglyMeasurable_const
  have hknot : ¬ Integrable
      (fun p : ℝ × Y => (M.G (p.1 - t p.1) - M.G (-M.d)) * M.f p.1 p.2 a') M.ν := fun h =>
    hnot ((h.add (hfa.const_mul (M.G (-M.d)))).congr
      (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring))
  exact aux_gen_exists_truncation_level hkm hk0 hfa hf0 hknot B

-- (Internal helper, not a book item.)
theorem aux_gen_principal_integrable_of_secondBest_confined (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {s : ℝ → ℝ} {a : ℝ} (hsb : M.IsSecondBest s a)
    {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t)) {a' : ℝ}
    (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t)) M.A a')
    (hIR : M.Hbar ≤ M.agentEU (payoffOnly t) a')
    {l : ℝ} (hl : l ∈ M.A) (hla : l < a')
    (hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 l) M.ν)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν)
    {v : ℝ} (hv : v ∈ M.A) (hav : a' ≤ v)
    (hcoer : ∀ b ∈ M.A, v < b →
      (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) + M.U M.c - M.V b <
        M.agentEU (payoffOnly t) a') :
    Integrable (fun p : ℝ × Y => M.G (p.1 - t p.1) * M.f p.1 p.2 a') M.ν := by
  by_contra hnot
  have ha' : a' ∈ M.A := hmax.1
  obtain ⟨L, hL⟩ := aux_gen_truncation_level_of_heavy hM hG hU ht ha' hnot
    (max (M.principalEU (payoffOnly s) a - M.G (-M.d) + 1)
      ((∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν) + 3))
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine aux_gen_principal_integrable_of_secondBest_core hM hV hFa hA hG hU hsb ht hmax hIR hl hla
    hlight hg hv hav (lt_of_le_of_lt (le_max_left _ _) hL) (lt_of_le_of_lt (le_max_right _ _) hL)
    (εmax := 1) (Kmin := 0) one_pos ?_
  intro ε' K' hε' _ _ b hb hvb
  have h1 := aux_gen_steer_le_firstBest hM hG hU ht hb (K := K') (L := (L : ℝ)) hε'.le hL0 hg
  have h2 := hcoer b hb hvb
  have h3 := aux_gen_steer_agentEU_ge hM hG hU ht ha' (K := K') (L := (L : ℝ)) hε'.le hL0 hg
  linarith

-- (Internal helper, not a book item.)
theorem aux_gen_principal_integrable_of_secondBest_gap (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {s : ℝ → ℝ} {a : ℝ} (hsb : M.IsSecondBest s a)
    {t : ℝ → ℝ} (ht : M.InClass (payoffOnly t)) {a' : ℝ}
    (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t)) M.A a')
    (hIR : M.Hbar ≤ M.agentEU (payoffOnly t) a')
    {l : ℝ} (hl : l ∈ M.A) (hla : l < a')
    (hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 l) M.ν)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν)
    {v : ℝ} (hv : v ∈ M.A) (hav : a' ≤ v) {K₀ δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ b ∈ M.A, v < b → M.agentEU (payoffOnly t) b +
      ∫ p in Prod.fst ⁻¹' Ioi K₀, (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b ∂M.ν ≤
        M.agentEU (payoffOnly t) a' - δ) :
    Integrable (fun p : ℝ × Y => M.G (p.1 - t p.1) * M.f p.1 p.2 a') M.ν := by
  by_contra hnot
  have ha' : a' ∈ M.A := hmax.1
  obtain ⟨L, hL⟩ := aux_gen_truncation_level_of_heavy hM hG hU ht ha' hnot
    (max (M.principalEU (payoffOnly s) a - M.G (-M.d) + 1)
      ((∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν) + 3))
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine aux_gen_principal_integrable_of_secondBest_core hM hV hFa hA hG hU hsb ht hmax hIR hl hla
    hlight hg hv hav (lt_of_le_of_lt (le_max_left _ _) hL) (lt_of_le_of_lt (le_max_right _ _) hL)
    (εmax := δ / (2 * ((L : ℝ) + 1))) (Kmin := K₀) (by positivity) ?_
  intro ε' K' hε' hε'M hK' b hb hvb
  obtain ⟨e2, -, -⟩ := aux_gen_steer_gain_bounds hM hG hU ht hb (K := K') (L := (L : ℝ)) hε'.le
    hL0 hg
  have u2 := aux_gen_steer_gain_room hM hG hU ht hb (K := K') (L := (L : ℝ)) hε'.le hL0 hg
  have hΨL := aux_gen_steerPsi_integral_le hM hG hU ht hb (K := K') (L := (L : ℝ)) hε'.le hL0
  have hroom0 : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b := by
    filter_upwards [aux_gen_steer_ae hM hG hU ht (K := K') hε'.le hL0, hM.support b hb]
      with p hp hfp
    obtain ⟨-, -, -, -, -, -, -, h8, h9, -, -⟩ := hp
    exact mul_nonneg (by linarith) hfp.le
  have hUti : Integrable (fun p : ℝ × Y => M.U (t p.1) * M.f p.1 p.2 b) M.ν := ht.2 b hb
  have hroomi : Integrable
      (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b) M.ν :=
    ((hg b hb).sub (hUti.sub ((hM.density b hb).1.const_mul (M.U M.c)))).congr
      (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
  have htail : ∫ p in Prod.fst ⁻¹' Ioi K', (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b ∂M.ν ≤
      ∫ p in Prod.fst ⁻¹' Ioi K₀, (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b ∂M.ν :=
    setIntegral_mono_set hroomi.integrableOn (ae_restrict_of_ae hroom0)
      (HasSubset.Subset.eventuallyLE (preimage_mono (Ioi_subset_Ioi hK')))
  have hg1 := hgap b hb hvb
  have h3 := aux_gen_steer_agentEU_ge hM hG hU ht ha' (K := K') (L := (L : ℝ)) hε'.le hL0 hg
  have hεL : ε' * ∫ p, auxGenSteerPsi M t ε' K' L p.1 * M.f p.1 p.2 b ∂M.ν ≤ ε' * L :=
    mul_le_mul_of_nonneg_left hΨL hε'.le
  have hεM : ε' * L ≤ δ / 2 := by
    have hq : (L : ℝ) / ((L : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc ε' * L ≤ δ / (2 * ((L : ℝ) + 1)) * L := mul_le_mul_of_nonneg_right hε'M hL0
      _ = δ / 2 * ((L : ℝ) / ((L : ℝ) + 1)) := by field_simp
      _ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = δ / 2 := mul_one _
  rw [e2]
  linarith

-- (Internal helper, not a book item.)
theorem aux_gen_false_of_confined_heavy_implementation (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {s : ℝ → ℝ} {a : ℝ} (hsb : M.IsSecondBest s a)
    (hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a) M.ν)
    (h7 : ((∀ b ∈ M.A,
          Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
        ∃ t' : ℝ → ℝ, ∃ a'' : ℝ, M.InClass (payoffOnly t') ∧
          Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t')) M.A a'' ∧
          M.Hbar ≤ M.agentEU (payoffOnly t') a'' ∧
          ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - t' p.1) * M.f p.1 p.2 a'') M.ν ∧
          ∃ v ∈ M.A, a'' ≤ v ∧
            ((∀ b ∈ M.A, v < b →
              (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) + M.U M.c - M.V b <
                M.agentEU (payoffOnly t') a'') ∨
            ∃ K₀ δ : ℝ, 0 < δ ∧ ∀ b ∈ M.A, v < b → M.agentEU (payoffOnly t') b +
              ∫ p in Prod.fst ⁻¹' Ioi K₀, (M.U (M.d + p.1) - M.U (t' p.1)) * M.f p.1 p.2 b ∂M.ν ≤
                M.agentEU (payoffOnly t') a'' - δ))) :
    False := by
  obtain ⟨hg, t', a'', ht', hmax'', hIR'', hheavy, v, hv, hav, h⟩ := h7
  have ha'' : a'' ∈ M.A := hmax''.1
  have hcd : ∀ᵐ p ∂M.ν, M.c ≤ M.d + p.1 :=
    (ht'.1 : ∀ᵐ p ∂M.ν, payoffOnly t' p.1 p.2 ∈ Icc M.c (M.d + p.1)).mono
      fun p hp => hp.1.trans hp.2
  have hheavyc : ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a'') M.ν :=
    fun h => hheavy (aux_gen_G_rule_integrable_of_top hM hU hG ht' ha'' h)
  have hlt : a < a'' :=
    aux_gen_secondBest_lt_of_heavy hM hFa hA hG hcd hsb.1.2.2.2.1 ha'' hlight hheavyc
  rcases h with hcoer | ⟨K₀, δ, hδ, hgap⟩
  · exact hheavy (aux_gen_principal_integrable_of_secondBest_confined hM hV hFa hA hG hU hsb ht'
      hmax'' hIR'' hsb.1.2.2.2.1 hlt hlight hg hv hav hcoer)
  · exact hheavy (aux_gen_principal_integrable_of_secondBest_gap hM hV hFa hA hG hU hsb ht'
      hmax'' hIR'' hsb.1.2.2.2.1 hlt hlight hg hv hav hδ hgap)

-- (Internal helper, not a book item.)
theorem aux_gen_false_of_deterred_heavy_implementation (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {s : ℝ → ℝ} {a : ℝ} (hsb : M.IsSecondBest s a)
    (hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a) M.ν)
    (h7 : ((∀ b ∈ M.A,
          Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
        ∃ t' : ℝ → ℝ, ∃ a'' : ℝ, M.InClass (payoffOnly t') ∧
          Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t')) M.A a'' ∧
          M.Hbar ≤ M.agentEU (payoffOnly t') a'' ∧
          ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - t' p.1) * M.f p.1 p.2 a'') M.ν ∧
          ∃ v ∈ M.A, a'' ≤ v ∧
            ∀ L : ℕ, ∃ εmax > (0 : ℝ), ∃ Kmin : ℝ, ∀ ε' K' : ℝ, 0 < ε' → ε' ≤ εmax →
              Kmin ≤ K' → ∀ b ∈ M.A, v < b →
                M.agentEU (payoffOnly (auxGenSteer M t' ε' K' L)) b <
                  M.agentEU (payoffOnly (auxGenSteer M t' ε' K' L)) a'')) :
    False := by
  obtain ⟨hg, t', a'', ht', hmax'', hIR'', hheavy, v, hv, hav, hhi⟩ := h7
  have ha'' : a'' ∈ M.A := hmax''.1
  have hcd : ∀ᵐ p ∂M.ν, M.c ≤ M.d + p.1 :=
    (ht'.1 : ∀ᵐ p ∂M.ν, payoffOnly t' p.1 p.2 ∈ Icc M.c (M.d + p.1)).mono
      fun p hp => hp.1.trans hp.2
  have hheavyc : ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a'') M.ν :=
    fun h => hheavy (aux_gen_G_rule_integrable_of_top hM hU hG ht' ha'' h)
  have hlt : a < a'' :=
    aux_gen_secondBest_lt_of_heavy hM hFa hA hG hcd hsb.1.2.2.2.1 ha'' hlight hheavyc
  obtain ⟨L, hL⟩ := aux_gen_truncation_level_of_heavy hM hG hU ht' ha'' hheavy
    (max (M.principalEU (payoffOnly s) a - M.G (-M.d) + 1)
      ((∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 a ∂M.ν) + 3))
  obtain ⟨εmax, hεmax, Kmin, hhigh⟩ := hhi L
  exact aux_gen_principal_integrable_of_secondBest_core hM hV hFa hA hG hU hsb ht' hmax'' hIR''
    hsb.1.2.2.2.1 hlt hlight hg hv hav (lt_of_le_of_lt (le_max_left _ _) hL)
    (lt_of_le_of_lt (le_max_right _ _) hL) hεmax hhigh

def aux_gen_ce_integrable_residual_unconfined_asProp : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] {M : SignalModel Y}
    (_hM : M.Standing)
    (_hV : M.MarginalDisutilityPos)
    (_hFa : M.FaNonpos) (_hFa' : M.FaNegSomewhere) (_h21 : M.InFootnote21Class)
    (s : ℝ → ℝ) (a : ℝ) (_hsb : M.IsSecondBest s a) (_hinterior : a ∈ interior M.A)
    (_hband : M.StrictlyInsideBand s)
    (_hG : M.PrincipalMarginalUtilityPos) (_hA : IsPreconnected M.A)
    (_hU : M.AgentMarginalUtilityNonneg) (_hsep : M.AgentChoiceWellSeparated s a)
    (_hquad : M.AgentChoiceQuadraticGrowth s a)
    (_hquadlb : M.AgentChoiceQuadraticLowerBound s a) (_hreg : M.DiffUnderIntegralAt s a)
    (_hzf : M.ZeroFreeAlongActions) (_hni : IsNoninformative M.A M.ν M.f)
    {σ : ℝ → Y → ℝ} {a' : ℝ} (_hdom : M.StrictlyParetoDominates σ a' s a) {t : ℝ → ℝ}
    (_ht : M.InClass (payoffOnly t))
    (_htW : ∀ b ∈ M.A, M.agentEU (payoffOnly t) b = M.agentEU σ b)
    {L : ℝ × Y → ℝ} (_hL : Integrable (fun p => L p * M.f p.1 p.2 a') M.ν)
    (_hLt : ∀ᵐ p ∂M.ν, L p ≤ M.G (p.1 - t p.1))
    (_hLσ : ∫ p, L p * M.f p.1 p.2 a' ∂M.ν = M.principalEU σ a')
    (_htop : ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a') M.ν)
    (_hmU : Integrable (fun p : ℝ × Y => deriv M.G (p.1 - s p.1) / deriv M.U (s p.1) *
      (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a) M.ν)
    (_hsub : ∀ u₀ > 0, ∃ w, M.c ≤ w ∧ deriv M.U w < u₀)
    (_hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a) M.ν)
    (_hlt : a < a')
    (_hcase : ¬ ((∃ Ub, (∀ w, M.c ≤ w → M.U w ≤ Ub) ∧
        IsCompact (M.A ∩ {b | M.V b ≤ Ub - M.agentEU (payoffOnly t) a'})) ∨
      (IsCompact M.A ∧
        Integrable (fun p : ℝ × Y => M.U (M.d + p.1) * M.f p.1 p.2 (sSup M.A)) M.ν)))
    (_hcase5 : ¬ ((∀ b ∈ M.A,
        Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
      ∃ v ∈ M.A, a' ≤ v ∧
        ((∀ b ∈ M.A, v < b →
          (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) + M.U M.c - M.V b <
            M.agentEU (payoffOnly t) a') ∨
        ∃ K₀ δ : ℝ, 0 < δ ∧ ∀ b ∈ M.A, v < b → M.agentEU (payoffOnly t) b +
          ∫ p in Prod.fst ⁻¹' Ioi K₀, (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b ∂M.ν ≤
            M.agentEU (payoffOnly t) a' - δ)))
    (_hcase7 : ¬ ((∀ b ∈ M.A,
          Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
        ∃ t' : ℝ → ℝ, ∃ a'' : ℝ, M.InClass (payoffOnly t') ∧
          Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t')) M.A a'' ∧
          M.Hbar ≤ M.agentEU (payoffOnly t') a'' ∧
          ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - t' p.1) * M.f p.1 p.2 a'') M.ν ∧
          ∃ v ∈ M.A, a'' ≤ v ∧
            ((∀ b ∈ M.A, v < b →
              (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) + M.U M.c - M.V b <
                M.agentEU (payoffOnly t') a'') ∨
            ∃ K₀ δ : ℝ, 0 < δ ∧ ∀ b ∈ M.A, v < b → M.agentEU (payoffOnly t') b +
              ∫ p in Prod.fst ⁻¹' Ioi K₀, (M.U (M.d + p.1) - M.U (t' p.1)) * M.f p.1 p.2 b ∂M.ν ≤
                M.agentEU (payoffOnly t') a'' - δ)))
    (_hcase7' : ¬ ((∀ b ∈ M.A,
          Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
        ∃ t' : ℝ → ℝ, ∃ a'' : ℝ, M.InClass (payoffOnly t') ∧
          Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t')) M.A a'' ∧
          M.Hbar ≤ M.agentEU (payoffOnly t') a'' ∧
          ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - t' p.1) * M.f p.1 p.2 a'') M.ν ∧
          ∃ v ∈ M.A, a'' ≤ v ∧
            ∀ L : ℕ, ∃ εmax > (0 : ℝ), ∃ Kmin : ℝ, ∀ ε' K' : ℝ, 0 < ε' → ε' ≤ εmax →
              Kmin ≤ K' → ∀ b ∈ M.A, v < b →
                M.agentEU (payoffOnly (auxGenSteer M t' ε' K' L)) b <
                  M.agentEU (payoffOnly (auxGenSteer M t' ε' K' L)) a'')),
    Integrable (fun p => M.G (p.1 - t p.1) * M.f p.1 p.2 a') M.ν

end SignalModel
end Papers.Holmstrom1979
