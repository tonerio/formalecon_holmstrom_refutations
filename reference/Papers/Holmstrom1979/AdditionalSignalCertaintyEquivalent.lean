-- Modified source slice of FormalEcon 0747db1a64949b3b1d744fa76eb46898fca7d518 (Apache-2.0).
-- Selected statements below are propositions, not assumed theorems.
/-
Holmström (1979), "Moral Hazard and Observability": *Remarks:* (4), printed p. 86. Full reference:
`papers/README.md`.
-/
import Papers.Holmstrom1979.AdditionalSignalDominance
import Papers.Holmstrom1979.CertaintyEquivalentRule
open MeasureTheory Set Filter Topology TopologicalSpace

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] {M : SignalModel Y}

-- (Internal helper, not a book item.)
lemma aux_r4_ce_rule {Z : Type*} (π : ℝ × Y → Z) (hM : M.Standing)
    (hU : M.AgentMarginalUtilityNonneg)
    {σ : ℝ → Y → ℝ} (hσ : M.InClass σ) {a' : ℝ} (ha' : a' ∈ M.A)
    {𝒢 : MeasurableSpace (ℝ × Y)} (h𝒢 : 𝒢 ≤ Prod.instMeasurableSpace)
    (hfst : Measurable[𝒢] (Prod.fst : ℝ × Y → ℝ))
    (hρ : ∀ b ∈ M.A, AEStronglyMeasurable[𝒢] (fun p => M.f p.1 p.2 b / M.f p.1 p.2 a') M.ν)
    (hκ : ∀ F : ℝ × Y → ℝ, StronglyMeasurable[𝒢] F → ∃ κ : Z → ℝ, ∀ᵐ p ∂M.ν, F p = κ (π p)) :
    ∃ t : Z → ℝ, M.InClass (fun x y => t (π (x, y))) ∧
      (∀ b ∈ M.A, M.agentEU (fun x y => t (π (x, y))) b = M.agentEU σ b) ∧
      ∀ᵐ p ∂M.ν, M.U (t (π p)) = (auxGenLaw M a')[fun q => M.U (σ q.1 q.2) | 𝒢] p ∧
        t (π p) ∈ Icc M.c (M.d + p.1) := by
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
  set t : Z → ℝ := fun z => auxGenUinv M (κ z) with ht
  have hpt : ∀ᵐ p ∂M.ν, M.U (t (π p)) = F p ∧ t (π p) ∈ Icc M.c (M.d + p.1) := by
    filter_upwards [hκF, hνQ.ae_le hFlo, hνQ.ae_le hFhi, hσ.1, hU] with p hκp hlo hhi hσp hUp
    have hcd : M.c ≤ M.d + p.1 := hσp.1.trans hσp.2
    have hsubJ : Icc M.c (M.d + p.1) ⊆ auxGenJ M := fun w hw => aux_gen_mem_J.2 ⟨hw.1, hUp w hw⟩
    obtain ⟨w, hw, hwκ⟩ := intermediate_value_Icc hcd hUc.continuousOn
      (show κ (π p) ∈ Icc (M.U M.c) (M.U (M.d + p.1)) by rw [← hκp]; exact ⟨hlo, hhi⟩)
    obtain ⟨hgJ, hgU⟩ := aux_gen_Uinv_spec (M := M) ⟨w, hsubJ hw, hwκ⟩
    have hdJ : M.d + p.1 ∈ auxGenJ M := hsubJ ⟨hcd, le_rfl⟩
    refine ⟨by rw [hgU, hκp], (aux_gen_mem_J.1 hgJ).1, ?_⟩
    rw [← hmonoJ.le_iff_le hgJ hdJ, hgU, ← hκp]
    exact hhi
  have hkey : ∀ b ∈ M.A, Integrable (fun p => M.U (t (π p)) * M.f p.1 p.2 b) M.ν ∧
      ∫ p, M.U (t (π p)) * M.f p.1 p.2 b ∂M.ν = ∫ p, M.U (σ p.1 p.2) * M.f p.1 p.2 b ∂M.ν := by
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
    have hpt' : (fun p => M.U (t (π p)) * M.f p.1 p.2 b) =ᵐ[M.ν]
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
  rw [aux_gen_agentEU_eq hM (σ := fun x y => t (π (x, y))) hb (hkey b hb).1,
    aux_gen_agentEU_eq hM hb (hσ.2 b hb)]
  exact congrArg (· - M.V b) (hkey b hb).2

-- (Internal helper, not a book item.)
lemma aux_r4_ce_principal {Z : Type*} (π : ℝ × Y → Z) (hM : M.Standing)
    (hU : M.AgentMarginalUtilityNonneg)
    (hG : M.PrincipalMarginalUtilityPos) {σ : ℝ → Y → ℝ} (hσ : M.InClass σ) {a' : ℝ}
    (ha' : a' ∈ M.A) (hσG : Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') M.ν)
    {𝒢 : MeasurableSpace (ℝ × Y)} (h𝒢 : 𝒢 ≤ Prod.instMeasurableSpace)
    (hfst : Measurable[𝒢] (Prod.fst : ℝ × Y → ℝ)) {t : Z → ℝ}
    (ht : ∀ᵐ p ∂M.ν, M.U (t (π p)) = (auxGenLaw M a')[fun q => M.U (σ q.1 q.2) | 𝒢] p ∧
      t (π p) ∈ Icc M.c (M.d + p.1)) :
    ∃ L : ℝ × Y → ℝ, Integrable (fun p => L p * M.f p.1 p.2 a') M.ν ∧
      (∀ᵐ p ∂M.ν, L p ≤ M.G (p.1 - t (π p))) ∧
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
    have htσ : t (π p) ≤ σbar := by
      by_contra hlt
      push Not at hlt
      have := hUm ⟨h1, h2⟩ htp.2 hlt
      rw [htp.1] at this
      linarith
    have hGm := aux_strictMonoOn_G hM (lo := -M.d) (hi := p.1 - M.c) (fun z hz => by
      have := hGp (p.1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
    have h5 : M.G (p.1 - σbar) ≤ M.G (p.1 - t (π p)) :=
      hGm.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [htp.2.2], by linarith [htp.2.1]⟩
        (by linarith)
    exact h4.trans h5
  · have e1 : ∫ p, (Q[Gσ | 𝒢]) p * M.f p.1 p.2 a' ∂M.ν = ∫ p, (Q[Gσ | 𝒢]) p ∂Q := by
      rw [hQint]; congr 1; funext p; ring
    rw [e1, integral_condExp h𝒢, hQint]
    unfold SignalModel.principalEU
    congr 1; funext p; simp only [hGσdef]; ring

-- (Internal helper, not a book item.)
lemma aux_r4_G_rule_bounds (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos) {σ : ℝ → Y → ℝ}
    (ht : M.InClass σ) :
    ∀ᵐ p ∂M.ν, M.G (-M.d) ≤ M.G (p.1 - σ p.1 p.2) ∧ M.G (p.1 - σ p.1 p.2) ≤ M.G (p.1 - M.c) := by
  filter_upwards [ht.1, hG] with p hp hGp
  have hp' : σ p.1 p.2 ∈ Icc M.c (M.d + p.1) := hp
  have hGm := aux_strictMonoOn_G hM (lo := -M.d) (hi := p.1 - M.c) (fun z hz => by
    have := hGp (p.1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
    simpa using this)
  have h1 : M.G (-M.d) ≤ M.G (p.1 - σ p.1 p.2) :=
    hGm.monotoneOn ⟨le_refl _, by linarith [hp'.1, hp'.2]⟩
      ⟨by linarith [hp'.1, hp'.2], by linarith [hp'.1, hp'.2]⟩ (by linarith [hp'.2])
  have h2 : M.G (p.1 - σ p.1 p.2) ≤ M.G (p.1 - M.c) :=
    hGm.monotoneOn ⟨by linarith [hp'.1, hp'.2], by linarith [hp'.1, hp'.2]⟩
      ⟨by linarith [hp'.1, hp'.2], le_refl _⟩ (by linarith [hp'.1])
  exact ⟨h1, h2⟩

-- (Internal helper, not a book item.)
lemma aux_r4_G_rule_aesm (hM : M.Standing) (hU : M.AgentMarginalUtilityNonneg) {σ : ℝ → Y → ℝ}
    (ht : M.InClass σ) {a' : ℝ} (ha' : a' ∈ M.A) :
    AEStronglyMeasurable (fun p : ℝ × Y => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') M.ν := by
  have h1 : AEMeasurable (fun p : ℝ × Y => σ p.1 p.2) M.ν :=
    aux_gen_aemeasurable_rule hM hU ht ha'
  have h2 : AEMeasurable (fun p : ℝ × Y => p.1 - σ p.1 p.2) M.ν :=
    (measurable_fst.aemeasurable).sub h1
  have h3 : AEStronglyMeasurable (fun p : ℝ × Y => M.G (p.1 - σ p.1 p.2)) M.ν :=
    (aux_continuous_G hM).comp_aestronglyMeasurable h2.aestronglyMeasurable
  exact h3.mul (hM.density a' ha').1.aestronglyMeasurable

-- (Internal helper, not a book item.)
lemma aux_r4_G_rule_integrable_of_top (hM : M.Standing) (hU : M.AgentMarginalUtilityNonneg)
    (hG : M.PrincipalMarginalUtilityPos) {σ : ℝ → Y → ℝ} (ht : M.InClass σ)
    {a' : ℝ} (ha' : a' ∈ M.A)
    (htop : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a') M.ν) :
    Integrable (fun p : ℝ × Y => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') M.ν := by
  have hb := aux_r4_G_rule_bounds hM hG ht
  refine integrable_of_le_of_le (aux_r4_G_rule_aesm hM hU ht ha') ?_ ?_
    ((hM.density a' ha').1.const_mul (M.G (-M.d))) htop
  · filter_upwards [hb, hM.support a' ha'] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp.1 hfp.le
  · filter_upwards [hb, hM.support a' ha'] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp.2 hfp.le

section R4Steer

variable (M)

-- (Internal helper, not a book item.)
noncomputable def auxR4Bonus (τ : ℝ → Y → ℝ) (ε L x : ℝ) (y : Y) : ℝ :=
  if ε * L ≤ M.U (M.d + x) - M.U (τ x y) then min (M.G (x - τ x y) - M.G (-M.d)) L else 0

-- (Internal helper, not a book item.)
noncomputable def auxR4SteerPsi (τ : ℝ → Y → ℝ) (ε K L x : ℝ) (y : Y) : ℝ :=
  if x ≤ K then auxR4Bonus M τ ε L x y else 0

-- (Internal helper, not a book item.)
noncomputable def auxR4Steer (τ : ℝ → Y → ℝ) (ε K L x : ℝ) (y : Y) : ℝ :=
  if x ≤ K then auxGenUinv M (M.U (τ x y) + ε * auxR4Bonus M τ ε L x y) else M.d + x

variable {M}

-- (Internal helper, not a book item.)
lemma aux_r4g_steer_pointwise (hM : M.Standing) {τ : ℝ → Y → ℝ} {ε K L x : ℝ} {y : Y} (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (htx : τ x y ∈ Icc M.c (M.d + x))
    (hUx : ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u)
    (hGx : ∀ u ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - u)) :
    0 ≤ auxR4Bonus M τ ε L x y ∧ auxR4Bonus M τ ε L x y ≤ L ∧
    ε * auxR4Bonus M τ ε L x y ≤ M.U (M.d + x) - M.U (τ x y) ∧
    M.U (τ x y) + ε * auxR4Bonus M τ ε L x y ∈ M.U '' auxGenJ M ∧
    auxR4Steer M τ ε K L x y ∈ Icc (τ x y) (M.d + x) ∧
    M.U (auxR4Steer M τ ε K L x y) =
      (if x ≤ K then M.U (τ x y) + ε * auxR4Bonus M τ ε L x y else M.U (M.d + x)) ∧
    M.U M.c ≤ M.U (τ x y) ∧ M.U (τ x y) ≤ M.U (auxR4Steer M τ ε K L x y) ∧
    M.U (auxR4Steer M τ ε K L x y) ≤ M.U (M.d + x) ∧
    0 ≤ M.G (x - τ x y) - M.G (-M.d) ∧ 0 ≤ M.G (x - auxR4Steer M τ ε K L x y) - M.G (-M.d) := by
  have hcd : M.c ≤ M.d + x := htx.1.trans htx.2
  have hUm : StrictMonoOn M.U (Icc M.c (M.d + x)) := aux_strictMonoOn_U hM hUx
  have hUmono := hUm.monotoneOn
  have hGm : StrictMonoOn M.G (Icc (-M.d) (x - M.c)) :=
    aux_strictMonoOn_G hM (lo := -M.d) (hi := x - M.c) (fun z hz => by
      have := hGx (x - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
  have hk0 : 0 ≤ M.G (x - τ x y) - M.G (-M.d) := by
    have : M.G (-M.d) ≤ M.G (x - τ x y) :=
      hGm.monotoneOn ⟨le_refl _, by linarith [htx.1, htx.2]⟩
        ⟨by linarith [htx.2], by linarith [htx.1]⟩ (by linarith [htx.2])
    linarith
  have hroom : 0 ≤ M.U (M.d + x) - M.U (τ x y) := by
    have : M.U (τ x y) ≤ M.U (M.d + x) := hUmono htx ⟨hcd, le_refl _⟩ htx.2
    linarith
  have hb0 : 0 ≤ auxR4Bonus M τ ε L x y := by
    unfold auxR4Bonus; split_ifs
    · exact le_min hk0 hL
    · exact le_refl _
  have hbL : auxR4Bonus M τ ε L x y ≤ L := by
    unfold auxR4Bonus; split_ifs
    · exact min_le_right _ _
    · exact hL
  have hbroom : ε * auxR4Bonus M τ ε L x y ≤ M.U (M.d + x) - M.U (τ x y) := by
    unfold auxR4Bonus; split_ifs with h
    · calc ε * min (M.G (x - τ x y) - M.G (-M.d)) L ≤ ε * L :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hε
        _ ≤ _ := h
    · simpa using hroom
  have hκ1 : M.U (τ x y) ≤ M.U (τ x y) + ε * auxR4Bonus M τ ε L x y := by
    have := mul_nonneg hε hb0; linarith
  have hκ2 : M.U (τ x y) + ε * auxR4Bonus M τ ε L x y ≤ M.U (M.d + x) := by linarith
  have hJ : Icc (τ x y) (M.d + x) ⊆ auxGenJ M := fun w hw =>
    aux_gen_mem_J.2 ⟨htx.1.trans hw.1, hUx w ⟨htx.1.trans hw.1, hw.2⟩⟩
  have hκJ : M.U (τ x y) + ε * auxR4Bonus M τ ε L x y ∈ M.U '' auxGenJ M :=
    image_mono hJ (intermediate_value_Icc htx.2 (aux_continuous_U hM).continuousOn ⟨hκ1, hκ2⟩)
  obtain ⟨hinvJ, hinvU⟩ := aux_gen_Uinv_spec hκJ
  have hUJ := aux_gen_strictMonoOn_U_J hM
  have htJ : τ x y ∈ auxGenJ M := hJ ⟨le_refl _, htx.2⟩
  have hdJ : M.d + x ∈ auxGenJ M := hJ ⟨htx.2, le_refl _⟩
  have hlo : τ x y ≤ auxGenUinv M (M.U (τ x y) + ε * auxR4Bonus M τ ε L x y) :=
    (hUJ.le_iff_le htJ hinvJ).1 (by rw [hinvU]; exact hκ1)
  have hhi : auxGenUinv M (M.U (τ x y) + ε * auxR4Bonus M τ ε L x y) ≤ M.d + x :=
    (hUJ.le_iff_le hinvJ hdJ).1 (by rw [hinvU]; exact hκ2)
  have hr : auxR4Steer M τ ε K L x y ∈ Icc (τ x y) (M.d + x) := by
    unfold auxR4Steer; split_ifs
    · exact ⟨hlo, hhi⟩
    · exact ⟨htx.2, le_refl _⟩
  have hUr : M.U (auxR4Steer M τ ε K L x y) =
      (if x ≤ K then M.U (τ x y) + ε * auxR4Bonus M τ ε L x y else M.U (M.d + x)) := by
    unfold auxR4Steer; split_ifs
    · exact hinvU
    · rfl
  have hUc : M.U M.c ≤ M.U (τ x y) := hUmono ⟨le_refl _, hcd⟩ htx htx.1
  have hUtr : M.U (τ x y) ≤ M.U (auxR4Steer M τ ε K L x y) := by
    rw [hUr]; split_ifs
    · exact hκ1
    · exact hUmono htx ⟨hcd, le_refl _⟩ htx.2
  have hUrd : M.U (auxR4Steer M τ ε K L x y) ≤ M.U (M.d + x) := by
    rw [hUr]; split_ifs
    · exact hκ2
    · exact le_refl _
  have hkr : 0 ≤ M.G (x - auxR4Steer M τ ε K L x y) - M.G (-M.d) := by
    have : M.G (-M.d) ≤ M.G (x - auxR4Steer M τ ε K L x y) :=
      hGm.monotoneOn ⟨le_refl _, by linarith [htx.1, htx.2]⟩
        ⟨by linarith [hr.2], by linarith [hr.1, htx.1]⟩ (by linarith [hr.2])
    linarith
  exact ⟨hb0, hbL, hbroom, hκJ, hr, hUr, hUc, hUtr, hUrd, hk0, hkr⟩


-- (Internal helper, not a book item.)
lemma aux_r4g_steer_ae (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    ∀ᵐ p ∂M.ν, 0 ≤ auxR4Bonus M τ ε L p.1 p.2 ∧ auxR4Bonus M τ ε L p.1 p.2 ≤ L ∧
    ε * auxR4Bonus M τ ε L p.1 p.2 ≤ M.U (M.d + p.1) - M.U (τ p.1 p.2) ∧
    M.U (τ p.1 p.2) + ε * auxR4Bonus M τ ε L p.1 p.2 ∈ M.U '' auxGenJ M ∧
    auxR4Steer M τ ε K L p.1 p.2 ∈ Icc (τ p.1 p.2) (M.d + p.1) ∧
    M.U (auxR4Steer M τ ε K L p.1 p.2) =
      (if p.1 ≤ K then M.U (τ p.1 p.2) + ε * auxR4Bonus M τ ε L p.1 p.2 else M.U (M.d + p.1)) ∧
    M.U M.c ≤ M.U (τ p.1 p.2) ∧ M.U (τ p.1 p.2) ≤ M.U (auxR4Steer M τ ε K L p.1 p.2) ∧
    M.U (auxR4Steer M τ ε K L p.1 p.2) ≤ M.U (M.d + p.1) ∧
    0 ≤ M.G (p.1 - τ p.1 p.2) - M.G (-M.d) ∧
    0 ≤ M.G (p.1 - auxR4Steer M τ ε K L p.1 p.2) - M.G (-M.d) := by
  filter_upwards [ht.1, hU, hG] with p h1 h2 h3
  exact aux_r4g_steer_pointwise hM hε hL h1 h2 h3

-- (Internal helper, not a book item.)
lemma aux_r4g_steer_aemeasurable (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    AEMeasurable (fun p : ℝ × Y => auxR4Steer M τ ε K L p.1 p.2) M.ν ∧
    AEMeasurable (fun p : ℝ × Y => auxR4SteerPsi M τ ε K L p.1 p.2) M.ν := by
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
  have ht' := aux_gen_aemeasurable_rule hM hU (σ := τ) ht hb
  have hκ : AEMeasurable (fun p : ℝ × Y => M.U (τ p.1 p.2) + ε * auxR4Bonus M τ ε L p.1 p.2) M.ν :=
    hΦ.comp_aemeasurable (measurable_fst.aemeasurable.prodMk ht')
  have hmem : ∀ᵐ p ∂M.ν,
      M.U (τ p.1 p.2) + ε * auxR4Bonus M τ ε L p.1 p.2 ∈ M.U '' auxGenJ M := by
    filter_upwards [aux_r4g_steer_ae hM hG hU ht (K := K) hε hL] with p hp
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
lemma aux_r4g_steer_G_integrable (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    Integrable
      (fun p : ℝ × Y => M.G (p.1 - auxR4Steer M τ ε K L p.1 p.2) * M.f p.1 p.2 b) M.ν := by
  obtain ⟨hr, -⟩ := aux_r4g_steer_aemeasurable hM hG hU ht hb hε hL
  have hae := aux_r4g_steer_ae hM hG hU ht (K := K) hε hL
  have hGm : AEStronglyMeasurable
      (fun p : ℝ × Y => M.G (p.1 - auxR4Steer M τ ε K L p.1 p.2)) M.ν :=
    (aux_continuous_G hM).comp_aestronglyMeasurable
      (measurable_fst.aemeasurable.sub hr).aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-M.d) (max (K - M.c) (-M.d))) (aux_continuous_G hM).continuousOn
  refine (hM.density b hb).1.bdd_mul hGm (c := C) ?_
  filter_upwards [hae, ht.1] with p hp ht1
  have ht1' : τ p.1 p.2 ∈ Icc M.c (M.d + p.1) := ht1
  obtain ⟨-, -, -, -, h5, -⟩ := hp
  apply hC
  refine ⟨by linarith [h5.2], ?_⟩
  by_cases hxK : p.1 ≤ K
  · have : p.1 - auxR4Steer M τ ε K L p.1 p.2 ≤ K - M.c := by linarith [h5.1, ht1'.1]
    exact this.trans (le_max_left _ _)
  · have : auxR4Steer M τ ε K L p.1 p.2 = M.d + p.1 := by unfold auxR4Steer; rw [if_neg hxK]
    rw [this]
    have e : p.1 - (M.d + p.1) = -M.d := by ring
    rw [e]
    exact le_max_right _ _

-- (Internal helper, not a book item.)
lemma aux_r4g_steer_principal_ge (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    M.G (-M.d) + ∫ p, min (M.G (p.1 - auxR4Steer M τ ε K L p.1 p.2) - M.G (-M.d)) L *
        M.f p.1 p.2 b ∂M.ν ≤
      M.principalEU (auxR4Steer M τ ε K L) b := by
  have hGi := aux_r4g_steer_G_integrable hM hG hU ht hb (K := K) hε hL
  have hae := aux_r4g_steer_ae hM hG hU ht (K := K) hε hL
  obtain ⟨hr, -⟩ := aux_r4g_steer_aemeasurable hM hG hU ht hb (K := K) hε hL
  have hfb := (hM.density b hb).1
  have hGm : AEStronglyMeasurable
      (fun p : ℝ × Y => M.G (p.1 - auxR4Steer M τ ε K L p.1 p.2)) M.ν :=
    (aux_continuous_G hM).comp_aestronglyMeasurable
      (measurable_fst.aemeasurable.sub hr).aestronglyMeasurable
  have hκm : AEStronglyMeasurable
      (fun p : ℝ × Y => min (M.G (p.1 - auxR4Steer M τ ε K L p.1 p.2) - M.G (-M.d)) L) M.ν :=
    ((hGm.aemeasurable.sub aemeasurable_const).min aemeasurable_const).aestronglyMeasurable
  have hκi : Integrable
      (fun p : ℝ × Y => min (M.G (p.1 - auxR4Steer M τ ε K L p.1 p.2) - M.G (-M.d)) L *
        M.f p.1 p.2 b) M.ν := by
    refine hfb.bdd_mul hκm (c := L) ?_
    filter_upwards [hae] with p hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hp
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min h11 hL)]
    exact min_le_right _ _
  have hsum : Integrable (fun p : ℝ × Y =>
      (M.G (-M.d) + min (M.G (p.1 - auxR4Steer M τ ε K L p.1 p.2) - M.G (-M.d)) L) *
        M.f p.1 p.2 b) M.ν :=
    ((hfb.const_mul (M.G (-M.d))).add hκi).congr
      (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
  have e : ∫ p, (M.G (-M.d) + min (M.G (p.1 - auxR4Steer M τ ε K L p.1 p.2) - M.G (-M.d)) L) *
      M.f p.1 p.2 b ∂M.ν = M.G (-M.d) + ∫ p, min (M.G (p.1 - auxR4Steer M τ ε K L p.1 p.2) -
        M.G (-M.d)) L * M.f p.1 p.2 b ∂M.ν := by
    simp_rw [add_mul]
    rw [integral_add (hfb.const_mul _) hκi, integral_const_mul, (hM.density b hb).2, mul_one]
  rw [← e]
  unfold SignalModel.principalEU
  refine integral_mono_ae hsum hGi ?_
  filter_upwards [hM.support b hb] with p hfp
  refine mul_le_mul_of_nonneg_right ?_ hfp.le
  linarith [min_le_left (M.G (p.1 - auxR4Steer M τ ε K L p.1 p.2) - M.G (-M.d)) L]

-- (Internal helper, not a book item.)
lemma aux_r4g_steer_tendsto (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {ε K : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hε0 : ∀ n, 0 ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0))
    (hK : ∀ x : ℝ, ∀ᶠ n in atTop, x ≤ K n) :
    ∀ᵐ p ∂M.ν,
      Tendsto (fun n => auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2) atTop
        (𝓝 (min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) L)) ∧
      Tendsto (fun n => min (M.G (p.1 - auxR4Steer M τ (ε n) (K n) L p.1 p.2) - M.G (-M.d)) L)
        atTop (𝓝 (min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) L)) := by
  filter_upwards [ht.1, hU, hG] with p ht1₀ hUp hGp
  have ht1 : τ p.1 p.2 ∈ Icc M.c (M.d + p.1) := ht1₀
  have hpt := fun n => aux_r4g_steer_pointwise hM (K := K n) (hε0 n) hL ht1 hUp hGp
  have hcd : M.c ≤ M.d + p.1 := ht1.1.trans ht1.2
  have hUm : StrictMonoOn M.U (Icc M.c (M.d + p.1)) := aux_strictMonoOn_U hM hUp
  have hroom0 : 0 ≤ M.U (M.d + p.1) - M.U (τ p.1 p.2) :=
    le_trans (mul_nonneg (hε0 0) (hpt 0).1) (hpt 0).2.2.1
  have hεL : Tendsto (fun n => ε n * L) atTop (𝓝 0) := by simpa using hε.mul_const L
  have hpsi : ∀ᶠ n in atTop, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 =
      min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) L := by
    rcases hroom0.lt_or_eq with hpos | hzero
    · filter_upwards [hK p.1, hεL.eventually_lt_const hpos] with n hn hlt
      unfold auxR4SteerPsi auxR4Bonus
      rw [if_pos hn, if_pos hlt.le]
    · have htd : τ p.1 p.2 = M.d + p.1 := hUm.injOn ht1 ⟨hcd, le_refl _⟩ (by linarith)
      have hk0 : M.G (p.1 - τ p.1 p.2) - M.G (-M.d) = 0 := by
        rw [htd]
        have e : p.1 - (M.d + p.1) = -M.d := by ring
        rw [e, sub_self]
      have hmin : min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) L = 0 := by
        rw [hk0]; exact min_eq_left hL
      filter_upwards [hK p.1] with n hn
      unfold auxR4SteerPsi auxR4Bonus
      rw [if_pos hn]
      split_ifs <;> rw [hmin]
  refine ⟨tendsto_const_nhds.congr' (hpsi.mono fun n hn => hn.symm), ?_⟩
  have hr : Tendsto (fun n => auxR4Steer M τ (ε n) (K n) L p.1 p.2) atTop (𝓝 (τ p.1 p.2)) := by
    refine tendsto_order.2 ⟨fun a' ha' => Eventually.of_forall fun n => ?_, fun a' ha' => ?_⟩
    · exact lt_of_lt_of_le ha' (hpt n).2.2.2.2.1.1
    · by_cases hda : M.d + p.1 < a'
      · exact Eventually.of_forall fun n => lt_of_le_of_lt (hpt n).2.2.2.2.1.2 hda
      · have ha'I : a' ∈ Icc M.c (M.d + p.1) := ⟨ht1.1.trans ha'.le, not_lt.1 hda⟩
        have hUa : M.U (τ p.1 p.2) < M.U a' := hUm ht1 ha'I ha'
        filter_upwards [hK p.1, hεL.eventually_lt_const (sub_pos.2 hUa)] with n hn hlt
        by_contra hcon
        have hle : a' ≤ auxR4Steer M τ (ε n) (K n) L p.1 p.2 := not_lt.1 hcon
        have hrI : auxR4Steer M τ (ε n) (K n) L p.1 p.2 ∈ Icc M.c (M.d + p.1) :=
          ⟨ht1.1.trans (hpt n).2.2.2.2.1.1, (hpt n).2.2.2.2.1.2⟩
        have h1 : M.U a' ≤ M.U (auxR4Steer M τ (ε n) (K n) L p.1 p.2) := hUm.monotoneOn ha'I hrI hle
        have h2 := (hpt n).2.2.2.2.2.1
        rw [if_pos hn] at h2
        have h3 : ε n * auxR4Bonus M τ (ε n) L p.1 p.2 ≤ ε n * L :=
          mul_le_mul_of_nonneg_left (hpt n).2.1 (hε0 n)
        linarith
  have hGr : Tendsto (fun n => M.G (p.1 - auxR4Steer M τ (ε n) (K n) L p.1 p.2)) atTop
      (𝓝 (M.G (p.1 - τ p.1 p.2))) :=
    ((aux_continuous_G hM).tendsto _).comp (tendsto_const_nhds.sub hr)
  exact (hGr.sub_const _).min tendsto_const_nhds


-- (Internal helper, not a book item.)
lemma aux_r4g_steer_inClass (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) :
    M.InClass (auxR4Steer M τ ε K L) ∧
    AEStronglyMeasurable (fun p : ℝ × Y => M.U (auxR4Steer M τ ε K L p.1 p.2)) M.ν ∧
    ∀ᵐ p ∂M.ν, M.U M.c ≤ M.U (τ p.1 p.2) ∧
      M.U (τ p.1 p.2) ≤ M.U (auxR4Steer M τ ε K L p.1 p.2) ∧
      M.U (auxR4Steer M τ ε K L p.1 p.2) ≤ M.U (M.d + p.1) := by
  obtain ⟨hr, -⟩ := aux_r4g_steer_aemeasurable hM hG hU ht hb hε hL
  have hae := aux_r4g_steer_ae hM hG hU ht (K := K) hε hL
  have hUr : AEStronglyMeasurable (fun p : ℝ × Y => M.U (auxR4Steer M τ ε K L p.1 p.2)) M.ν :=
    (aux_continuous_U hM).comp_aestronglyMeasurable hr.aestronglyMeasurable
  have hbd : ∀ᵐ p ∂M.ν, M.U M.c ≤ M.U (τ p.1 p.2) ∧
      M.U (τ p.1 p.2) ≤ M.U (auxR4Steer M τ ε K L p.1 p.2) ∧
      M.U (auxR4Steer M τ ε K L p.1 p.2) ≤ M.U (M.d + p.1) := by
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
    have hb' : |M.U (auxR4Steer M τ ε K L p.1 p.2)| ≤ |M.U M.c| + (M.U (M.d + p.1) - M.U M.c) := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (M.U M.c), le_abs_self (M.U M.c), hp.1, hp.2.1, hp.2.2]
    calc |M.U (auxR4Steer M τ ε K L p.1 p.2)| * M.f p.1 p.2 b'
        ≤ (|M.U M.c| + (M.U (M.d + p.1) - M.U M.c)) * M.f p.1 p.2 b' :=
          mul_le_mul_of_nonneg_right hb' hfp.le
      _ = _ := by ring

-- (Internal helper, not a book item.)
lemma aux_r4g_steer_gain_bounds (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) :
    M.agentEU (auxR4Steer M τ ε K L) b = M.agentEU τ b +
      ∫ p, (M.U (auxR4Steer M τ ε K L p.1 p.2) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b ∂M.ν ∧
    ε * ∫ p, auxR4SteerPsi M τ ε K L p.1 p.2 * M.f p.1 p.2 b ∂M.ν ≤
      ∫ p, (M.U (auxR4Steer M τ ε K L p.1 p.2) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b ∂M.ν ∧
    ∫ p, (M.U (auxR4Steer M τ ε K L p.1 p.2) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b ∂M.ν ≤
      ε * ∫ p, auxR4SteerPsi M τ ε K L p.1 p.2 * M.f p.1 p.2 b ∂M.ν +
        ∫ p in Prod.fst ⁻¹' Ioi K, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν := by
  obtain ⟨hcls, hUr, hbd⟩ := aux_r4g_steer_inClass hM hG hU ht hb hε hL hg
  have hae := aux_r4g_steer_ae hM hG hU ht (K := K) hε hL
  obtain ⟨-, hψ⟩ := aux_r4g_steer_aemeasurable hM hG hU ht hb hε hL
  have hfb := (hM.density b hb).1
  have hUri : Integrable
      (fun p : ℝ × Y => M.U (auxR4Steer M τ ε K L p.1 p.2) * M.f p.1 p.2 b) M.ν := hcls.2 b hb
  have hUti : Integrable (fun p : ℝ × Y => M.U (τ p.1 p.2) * M.f p.1 p.2 b) M.ν := ht.2 b hb
  have hdiff : Integrable
      (fun p : ℝ × Y => (M.U (auxR4Steer M τ ε K L p.1 p.2) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b) M.ν
          :=
    (hUri.sub hUti).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
  have hψi : Integrable
      (fun p : ℝ × Y => auxR4SteerPsi M τ ε K L p.1 p.2 * M.f p.1 p.2 b) M.ν := by
    refine hfb.bdd_mul hψ.aestronglyMeasurable (c := L) ?_
    filter_upwards [hae] with p hp
    obtain ⟨h1, h2, -⟩ := hp
    rw [Real.norm_eq_abs]
    unfold auxR4SteerPsi
    split_ifs
    · rw [abs_of_nonneg h1]; exact h2
    · simpa using hL
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_gen_agentEU_eq hM hb hUri, aux_gen_agentEU_eq hM hb hUti]
    have e : ∫ p, (M.U (auxR4Steer M τ ε K L p.1 p.2) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b ∂M.ν =
        (∫ p, M.U (auxR4Steer M τ ε K L p.1 p.2) * M.f p.1 p.2 b ∂M.ν) -
          ∫ p, M.U (τ p.1 p.2) * M.f p.1 p.2 b ∂M.ν := by
      rw [← integral_sub hUri hUti]
      congr 1
      ext p
      ring
    rw [e]
    ring
  · rw [← integral_const_mul]
    refine integral_mono_ae (hψi.const_mul ε) hdiff ?_
    filter_upwards [hae, hM.support b hb] with p hp hfp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hfp.le
    rw [h6]
    unfold auxR4SteerPsi
    have hroom' : (0 : ℝ) ≤ M.U (M.d + p.1) - M.U (τ p.1 p.2) := le_trans (mul_nonneg hε h1) h3
    split_ifs
    · linarith
    · simpa using hroom'
  · have hS : MeasurableSet (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)) :=
      measurable_fst measurableSet_Ioi
    have hind : Integrable ((Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)).indicator
        (fun p => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b)) M.ν := (hg b hb).indicator hS
    have e : ε * ∫ p, auxR4SteerPsi M τ ε K L p.1 p.2 * M.f p.1 p.2 b ∂M.ν +
        ∫ p in Prod.fst ⁻¹' Ioi K, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν =
        ∫ p, (ε * (auxR4SteerPsi M τ ε K L p.1 p.2 * M.f p.1 p.2 b) +
          (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)).indicator
            (fun p => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) p) ∂M.ν := by
      rw [integral_add (hψi.const_mul ε) hind, integral_const_mul, integral_indicator hS]
    rw [e]
    refine integral_mono_ae hdiff ((hψi.const_mul ε).add hind) ?_
    filter_upwards [hae, hM.support b hb, ht.1] with p hp hfp ht1
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
    rw [h6]
    unfold auxR4SteerPsi
    by_cases hxK : p.1 ≤ K
    · have hnot : p ∉ (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)) := fun h =>
        (not_lt.2 hxK) (by simpa using h)
      rw [Set.indicator_of_notMem hnot, if_pos hxK, if_pos hxK]
      have : (M.U (τ p.1 p.2) + ε * auxR4Bonus M τ ε L p.1 p.2 - M.U (τ p.1 p.2)) * M.f p.1 p.2 b =
          ε * (auxR4Bonus M τ ε L p.1 p.2 * M.f p.1 p.2 b) := by ring
      rw [this, add_zero]
    · have hmem : p ∈ (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)) := by simpa using not_le.1 hxK
      rw [Set.indicator_of_mem hmem, if_neg hxK, if_neg hxK]
      have : (M.U (M.d + p.1) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b ≤
          (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b :=
        mul_le_mul_of_nonneg_right (by linarith) hfp.le
      linarith

-- (Internal helper, not a book item.)
lemma aux_r4g_exists_best_response (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    {r τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    (hrm : AEStronglyMeasurable (fun p : ℝ × Y => M.U (r p.1 p.2)) M.ν)
    (hrb : ∀ᵐ p ∂M.ν,
      M.U M.c ≤ M.U (τ p.1 p.2) ∧ M.U (τ p.1 p.2) ≤ M.U (r p.1 p.2) ∧ M.U (r p.1 p.2) ≤ M.U (M.d +
          p.1))
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν)
    (hgc : ∀ b₀ ∈ M.A, ContinuousWithinAt
      (fun b => ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) M.A b₀)
    {G₀ : ℝ} (hG₀ : ∀ b ∈ M.A, ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤ G₀)
    {a' : ℝ} (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU τ) M.A a')
    {C₀ : ℝ} (hC₀ : M.U M.c + G₀ - M.agentEU τ a' ≤ C₀)
    (hVc : IsCompact (M.A ∩ {b | M.V b ≤ C₀})) :
    ∃ b ∈ M.A, M.V b ≤ C₀ ∧ Rubinstein.Lecture03.IsArgmax (M.agentEU r) M.A b := by
  have ha' : a' ∈ M.A := hmax.1
  have hri : ∀ b ∈ M.A, Integrable (fun p : ℝ × Y => M.U (r p.1 p.2) * M.f p.1 p.2 b) M.ν := by
    intro b hb
    refine (((hM.density b hb).1.const_mul |M.U M.c|).add (hg b hb)).mono'
      (hrm.mul (hM.density b hb).1.aestronglyMeasurable) ?_
    filter_upwards [hrb, hM.support b hb] with p hp hfp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp, Pi.add_apply]
    have hb' : |M.U (r p.1 p.2)| ≤ |M.U M.c| + (M.U (M.d + p.1) - M.U M.c) := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (M.U M.c), le_abs_self (M.U M.c), hp.1, hp.2.1, hp.2.2]
    calc |M.U (r p.1 p.2)| * M.f p.1 p.2 b
        ≤ (|M.U M.c| + (M.U (M.d + p.1) - M.U M.c)) * M.f p.1 p.2 b :=
          mul_le_mul_of_nonneg_right hb' hfp.le
      _ = _ := by ring
  have hWr : ∀ b ∈ M.A, M.agentEU r b =
      (∫ p, M.U (r p.1 p.2) * M.f p.1 p.2 b ∂M.ν) - M.V b :=
    fun b hb => aux_gen_agentEU_eq hM hb (hri b hb)
  have hWt : ∀ b ∈ M.A, M.agentEU τ b =
      (∫ p, M.U (τ p.1 p.2) * M.f p.1 p.2 b ∂M.ν) - M.V b :=
    fun b hb => aux_gen_agentEU_eq hM hb (ht.2 b hb)
  have hge : ∀ b ∈ M.A, M.agentEU τ b ≤ M.agentEU r b := by
    intro b hb
    rw [hWr b hb, hWt b hb]
    have : (∫ p, M.U (τ p.1 p.2) * M.f p.1 p.2 b ∂M.ν) ≤
        ∫ p, M.U (r p.1 p.2) * M.f p.1 p.2 b ∂M.ν :=
      integral_mono_ae (ht.2 b hb) (hri b hb) (by
        filter_upwards [hrb, hM.support b hb] with p hp hfp
        exact mul_le_mul_of_nonneg_right hp.2.1 hfp.le)
    linarith
  have hle : ∀ b ∈ M.A, M.agentEU r b ≤ M.U M.c + G₀ - M.V b := by
    intro b hb
    rw [hWr b hb]
    have hdint : Integrable (fun p : ℝ × Y => M.U (M.d + p.1) * M.f p.1 p.2 b) M.ν :=
      (((hM.density b hb).1.const_mul (M.U M.c)).add (hg b hb)).congr
        (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
    have h1 : (∫ p, M.U (r p.1 p.2) * M.f p.1 p.2 b ∂M.ν) ≤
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
  have hcont : ContinuousOn (M.agentEU r) (M.A ∩ {b | M.V b ≤ C₀}) := by
    intro b hb
    have hc1 : ContinuousWithinAt
        (fun b => ∫ p, (M.U (r p.1 p.2) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) M.A b :=
      aux_gen_integral_continuousWithinAt_of_dominated hM (hSA hb)
        (hrm.sub aestronglyMeasurable_const) (by
          filter_upwards [hrb] with p hp
          rw [abs_of_nonneg (by linarith [hp.1, hp.2.1])]
          linarith [hp.2.2]) hg (hgc b (hSA hb))
    have hc2 : ContinuousWithinAt M.V M.A b := (hV b (hSA hb)).1.continuousWithinAt
    have key : ∀ b' ∈ M.A, M.agentEU r b' =
        M.U M.c + (∫ p, (M.U (r p.1 p.2) - M.U M.c) * M.f p.1 p.2 b' ∂M.ν) - M.V b' := by
      intro b' hb'
      rw [hWr b' hb']
      have : ∫ p, M.U (r p.1 p.2) * M.f p.1 p.2 b' ∂M.ν =
          ∫ p, (M.U M.c * M.f p.1 p.2 b' + (M.U (r p.1 p.2) - M.U M.c) * M.f p.1 p.2 b') ∂M.ν := by
        congr 1
        ext p
        ring
      have hi : Integrable (fun p : ℝ × Y => (M.U (r p.1 p.2) - M.U M.c) * M.f p.1 p.2 b') M.ν :=
        ((hri b' hb').sub ((hM.density b' hb').1.const_mul _)).congr
          (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
      rw [this, integral_add ((hM.density b' hb').1.const_mul _) hi, integral_const_mul,
        (hM.density b' hb').2, mul_one]
    have : ContinuousWithinAt (M.agentEU r) M.A b := by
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
    have h3 : M.agentEU r a' ≤ M.agentEU r b :=
      isMaxOn_iff.1 hbmax a' ha'S
    linarith

-- (Internal helper, not a book item.)
theorem aux_r4g_principal_integrable_general (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {B : ℝ} (hcmp : ∀ ε K L b : ℝ, M.IsFeasible (auxR4Steer M τ ε K L) b →
      M.principalEU (auxR4Steer M τ ε K L) b ≤ B) {a' : ℝ}
    (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU τ) M.A a')
    (hIR : M.Hbar ≤ M.agentEU τ a')
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν)
    (hgc : ∀ b₀ ∈ M.A, ContinuousWithinAt
      (fun b => ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) M.A b₀)
    {G₀ : ℝ} (hG₀ : ∀ b ∈ M.A, ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤ G₀)
    {C₀ : ℝ} (hC₀ : M.U M.c + G₀ - M.agentEU τ a' ≤ C₀)
    (hVc : IsCompact (M.A ∩ {b | M.V b ≤ C₀}))
    (htail : ∀ η > 0, ∀ᶠ K : ℕ in atTop, ∀ b ∈ M.A ∩ {b | M.V b ≤ C₀},
      ∫ p in Prod.fst ⁻¹' Ioi (K : ℝ), (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤ η) :
    Integrable (fun p : ℝ × Y => M.G (p.1 - τ p.1 p.2) * M.f p.1 p.2 a') M.ν := by
  by_contra hnot
  have ha' : a' ∈ M.A := hmax.1
  have hfa := (hM.density a' ha').1
  have hf0 : ∀ b ∈ M.A, 0 ≤ᵐ[M.ν] fun p : ℝ × Y => M.f p.1 p.2 b := fun b hb =>
    (hM.support b hb).mono fun p hp => hp.le
  have hkb := aux_r4_G_rule_bounds hM hG ht
  have hk0 : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => M.G (p.1 - τ p.1 p.2) - M.G (-M.d) :=
    hkb.mono fun p hp => by
      change (0 : ℝ) ≤ M.G (p.1 - τ p.1 p.2) - M.G (-M.d)
      linarith [hp.1]
  have hkm : AEStronglyMeasurable (fun p : ℝ × Y => M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) M.ν :=
    ((aux_continuous_G hM).comp_aestronglyMeasurable
      (measurable_fst.aemeasurable.sub
        (aux_gen_aemeasurable_rule hM hU (σ := τ) ht ha')).aestronglyMeasurable).sub
      aestronglyMeasurable_const
  have hknot : ¬ Integrable
      (fun p : ℝ × Y => (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) * M.f p.1 p.2 a') M.ν := fun h =>
    hnot ((h.add (hfa.const_mul (M.G (-M.d)))).congr
      (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring))
  obtain ⟨L, hL⟩ := aux_gen_exists_truncation_level hkm hk0 hfa (hf0 a' ha') hknot
    (B - M.G (-M.d) + 1)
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
  have hcls := fun n => aux_r4g_steer_inClass hM hG hU ht ha' (K := (K n : ℝ))
    (L := (L : ℝ)) (hε0 n) hL0 hg
  have hbex : ∀ n : ℕ, ∃ b ∈ M.A, M.V b ≤ C₀ ∧
      Rubinstein.Lecture03.IsArgmax
        (M.agentEU (auxR4Steer M τ (ε n) (K n) L)) M.A b :=
    fun n => aux_r4g_exists_best_response hM hV ht (hcls n).2.1 (hcls n).2.2 hg hgc hG₀
      hmax hC₀ hVc
  choose b hbA hbV hbarg using hbex
  have hbS : ∀ n, b n ∈ M.A ∩ {b | M.V b ≤ C₀} := fun n => ⟨hbA n, hbV n⟩
  have hgain := fun n (b' : ℝ) (hb' : b' ∈ M.A) =>
    aux_r4g_steer_gain_bounds hM hG hU ht hb' (K := (K n : ℝ)) (L := (L : ℝ)) (hε0 n)
      hL0 hg
  have hae := fun n => aux_r4g_steer_ae hM hG hU ht (K := (K n : ℝ)) (L := (L : ℝ)) (hε0 n) hL0
  have hψ0 : ∀ n, ∀ b' ∈ M.A,
      0 ≤ ∫ p, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 * M.f p.1 p.2 b' ∂M.ν := by
    intro n b' hb'
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae n, hf0 b' hb'] with p hp hfp
    refine mul_nonneg ?_ hfp
    unfold auxR4SteerPsi
    split_ifs
    · exact hp.1
    · exact le_rfl
  have hWta' : ∀ n, M.agentEU τ a' ≤
      M.agentEU (auxR4Steer M τ (ε n) (K n) L) a' := by
    intro n
    obtain ⟨h1, h2, -⟩ := hgain n a' ha'
    have := mul_nonneg (hε0 n) (hψ0 n a' ha')
    linarith
  have hfeas : ∀ n, M.IsFeasible (auxR4Steer M τ (ε n) (K n) L) (b n) := by
    intro n
    refine ⟨(hcls n).1, aux_r4g_steer_G_integrable hM hG hU ht (hbA n) (K := (K n : ℝ))
      (hε0 n) hL0, ?_, hbarg n⟩
    have := (hbarg n).2 a' ha'
    linarith [hWta' n, hIR]
  have hP := fun n => hcmp _ _ _ _ (hfeas n)
  have hsteer : ∀ n, ∫ p, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 * M.f p.1 p.2 a' ∂M.ν ≤
      (∫ p, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 * M.f p.1 p.2 (b n) ∂M.ν) + ε n := by
    intro n
    obtain ⟨e1, l1, -⟩ := hgain n a' ha'
    obtain ⟨e2, -, u2⟩ := hgain n (b n) (hbA n)
    have hargb := (hbarg n).2 a' ha'
    have hargt := hmax.2 (b n) (hbA n)
    have htail' := hKtail n (b n) (hbS n)
    have key : ε n * ∫ p, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 * M.f p.1 p.2 a' ∂M.ν ≤
        ε n * ((∫ p, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 * M.f p.1 p.2 (b n) ∂M.ν) +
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
  have hlim := aux_r4g_steer_tendsto hM hG hU ht (ε := fun j => ε (φ j))
    (K := fun j => ((K (φ j) : ℕ) : ℝ)) hL0 (fun j => hε0 (φ j)) hεφ hKφ
  have hFint : ∀ j, Integrable (fun p : ℝ × Y => M.f p.1 p.2 (b (φ j))) M.ν := fun j =>
    (hM.density _ (hbA (φ j))).1
  have hF0 : ∀ j, ∀ᵐ p ∂M.ν, 0 ≤ M.f p.1 p.2 (b (φ j)) := fun j => hf0 _ (hbA (φ j))
  have hFint' : ∀ j, ∫ p, M.f p.1 p.2 (b (φ j)) ∂M.ν = ∫ p, M.f p.1 p.2 bb ∂M.ν := by
    intro j
    rw [(hM.density _ (hbA (φ j))).2, (hM.density bb hbbA).2]
  have hψm : ∀ j, AEStronglyMeasurable
      (fun p : ℝ × Y => auxR4SteerPsi M τ (ε (φ j)) (K (φ j)) L p.1 p.2) M.ν := fun j =>
    (aux_r4g_steer_aemeasurable hM hG hU ht ha' (K := (K (φ j) : ℝ)) (L := (L : ℝ))
      (hε0 (φ j)) hL0).2.aestronglyMeasurable
  have hψb : ∀ j, ∀ᵐ p ∂M.ν, |auxR4SteerPsi M τ (ε (φ j)) (K (φ j)) L p.1 p.2| ≤ L := by
    intro j
    filter_upwards [hae (φ j)] with p hp
    unfold auxR4SteerPsi
    split_ifs
    · rw [abs_of_nonneg hp.1]; exact hp.2.1
    · simp
  have hA' : Tendsto (fun j => ∫ p, auxR4SteerPsi M τ (ε (φ j)) (K (φ j)) L p.1 p.2 *
      M.f p.1 p.2 (b (φ j)) ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν)) :=
    aux_gen_tendsto_integral_moving hFint (hM.density bb hbbA).1 hF0 hFint'
      (Eventually.of_forall hdens) hψm hψb (hlim.mono fun p hp => hp.1)
  have hB' : Tendsto (fun j => ∫ p, auxR4SteerPsi M τ (ε (φ j)) (K (φ j)) L p.1 p.2 *
      M.f p.1 p.2 a' ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν)) :=
    aux_gen_tendsto_integral_moving (fun _ => hfa) hfa (fun _ => hf0 a' ha') (fun _ => rfl)
      (Eventually.of_forall fun p => tendsto_const_nhds) hψm hψb (hlim.mono fun p hp => hp.1)
  have hκm : ∀ j, AEStronglyMeasurable (fun p : ℝ × Y =>
      min (M.G (p.1 - auxR4Steer M τ (ε (φ j)) (K (φ j)) L p.1 p.2) - M.G (-M.d))
        (L : ℝ)) M.ν := by
    intro j
    obtain ⟨hr, -⟩ := aux_r4g_steer_aemeasurable hM hG hU ht ha' (K := (K (φ j) : ℝ))
      (L := (L : ℝ)) (hε0 (φ j)) hL0
    exact ((((aux_continuous_G hM).comp_aestronglyMeasurable
      (measurable_fst.aemeasurable.sub hr).aestronglyMeasurable).aemeasurable.sub
        aemeasurable_const).min aemeasurable_const).aestronglyMeasurable
  have hκb : ∀ j, ∀ᵐ p ∂M.ν,
      |min (M.G (p.1 - auxR4Steer M τ (ε (φ j)) (K (φ j)) L p.1 p.2) - M.G (-M.d))
        (L : ℝ)| ≤ L := by
    intro j
    filter_upwards [hae (φ j)] with p hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hp
    rw [abs_of_nonneg (le_min h11 hL0)]
    exact min_le_right _ _
  have hC' : Tendsto (fun j => ∫ p,
      min (M.G (p.1 - auxR4Steer M τ (ε (φ j)) (K (φ j)) L p.1 p.2) - M.G (-M.d)) (L : ℝ) *
        M.f p.1 p.2 (b (φ j)) ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν)) :=
    aux_gen_tendsto_integral_moving hFint (hM.density bb hbbA).1 hF0 hFint'
      (Eventually.of_forall hdens) hκm hκb (hlim.mono fun p hp => hp.2)
  have hΨle : (∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν) ≤
      ∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν := by
    have := le_of_tendsto_of_tendsto' hB' (hA'.add hεφ) fun j => hsteer (φ j)
    rwa [add_zero] at this
  have hev := hC'.eventually_const_lt (show
    (∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν) - 1 <
      ∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν by linarith)
  obtain ⟨j, hj⟩ := hev.exists
  have hPge := aux_r4g_steer_principal_ge hM hG hU ht (hbA (φ j)) (K := (K (φ j) : ℝ))
    (L := (L : ℝ)) (hε0 (φ j)) hL0
  have hPj := hP (φ j)
  linarith

-- (Internal helper, not a book item.)
theorem aux_r4g_principal_integrable_bounded (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {Ub : ℝ} (hUb : ∀ w, M.c ≤ w → M.U w ≤ Ub)
    {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {B : ℝ} (hcmp : ∀ ε K L b : ℝ, M.IsFeasible (auxR4Steer M τ ε K L) b →
      M.principalEU (auxR4Steer M τ ε K L) b ≤ B) {a' : ℝ}
    (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU τ) M.A a')
    (hIR : M.Hbar ≤ M.agentEU τ a')
    (hVc : IsCompact (M.A ∩ {b | M.V b ≤ Ub - M.agentEU τ a'})) :
    Integrable (fun p : ℝ × Y => M.G (p.1 - τ p.1 p.2) * M.f p.1 p.2 a') M.ν := by
  have ha' : a' ∈ M.A := hmax.1
  have hR0 : 0 ≤ Ub - M.U M.c := by linarith [hUb M.c le_rfl]
  have hR1 : 0 < Ub - M.U M.c + 1 := by linarith
  have hgS : ∀ᵐ p ∂M.ν, 0 ≤ M.U (M.d + p.1) - M.U M.c ∧
      M.U (M.d + p.1) - M.U M.c ≤ Ub - M.U M.c := by
    filter_upwards [ht.1, hU] with p hp hUp
    have hp' : τ p.1 p.2 ∈ Icc M.c (M.d + p.1) := hp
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
  have hC₀ : M.U M.c + (Ub - M.U M.c) - M.agentEU τ a' ≤
      Ub - M.agentEU τ a' := by linarith
  have ha'S : a' ∈ M.A ∩ {b | M.V b ≤ Ub - M.agentEU τ a'} := by
    refine ⟨ha', ?_⟩
    change M.V a' ≤ Ub - M.agentEU τ a'
    have hWt := aux_gen_agentEU_eq hM ha' (ht.2 a' ha')
    have hle : (∫ p, M.U (τ p.1 p.2) * M.f p.1 p.2 a' ∂M.ν) ≤
        ∫ p, Ub * M.f p.1 p.2 a' ∂M.ν := by
      refine integral_mono_ae (ht.2 a' ha') ((hM.density a' ha').1.const_mul Ub) ?_
      filter_upwards [ht.1, hM.support a' ha'] with p hp hfp
      exact mul_le_mul_of_nonneg_right (hUb _ hp.1) hfp.le
    rw [integral_const_mul, (hM.density a' ha').2, mul_one] at hle
    linarith
  have htail : ∀ η > 0, ∀ᶠ K : ℕ in atTop,
      ∀ b ∈ M.A ∩ {b | M.V b ≤ Ub - M.agentEU τ a'},
      ∫ p in Prod.fst ⁻¹' Ioi (K : ℝ), (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν ≤ η := by
    intro η hη
    obtain ⟨β, hβS, hleβ⟩ :
        ∃ β ∈ M.A ∩ {b | M.V b ≤ Ub - M.agentEU τ a'},
        ∀ b ∈ M.A ∩ {b | M.V b ≤ Ub - M.agentEU τ a'}, b ≤ β :=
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
  exact aux_r4g_principal_integrable_general hM hV hG hU ht hcmp hmax hIR hg hgc hG₀
    hC₀ hVc htail

-- (Internal helper, not a book item.)
theorem aux_r4g_principal_integrable_compact (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {B : ℝ} (hcmp : ∀ ε K L b : ℝ, M.IsFeasible (auxR4Steer M τ ε K L) b →
      M.principalEU (auxR4Steer M τ ε K L) b ≤ B) {a' : ℝ}
    (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU τ) M.A a')
    (hIR : M.Hbar ≤ M.agentEU τ a') (hAc : IsCompact M.A)
    (hUm : Integrable (fun p : ℝ × Y => M.U (M.d + p.1) * M.f p.1 p.2 (sSup M.A)) M.ν) :
    Integrable (fun p : ℝ × Y => M.G (p.1 - τ p.1 p.2) * M.f p.1 p.2 a') M.ν := by
  have ha' : a' ∈ M.A := hmax.1
  have hβA : sSup M.A ∈ M.A := hAc.sSup_mem ⟨a', ha'⟩
  have hAβ : ∀ b ∈ M.A, b ≤ sSup M.A := fun b hb => le_csSup hAc.bddAbove hb
  have hS : ∀ᵐ p ∂M.ν, p.1 ∈ {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u} := by
    filter_upwards [ht.1, hU] with p h1 h2
    have h1' : τ p.1 p.2 ∈ Icc M.c (M.d + p.1) := h1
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
        M.agentEU τ a'}) :=
    hAc.of_isClosed_subset (hVcont.preimage_isClosed_of_isClosed hAc.isClosed isClosed_Iic)
      inter_subset_left
  have htail : ∀ η > 0, ∀ᶠ K : ℕ in atTop, ∀ b ∈ M.A ∩ {b | M.V b ≤ M.U M.c +
      (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 (sSup M.A) ∂M.ν) -
        M.agentEU τ a'},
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
  exact aux_r4g_principal_integrable_general hM hV hG hU ht hcmp hmax hIR hg hgc hG₀
    le_rfl hVc htail

-- (Internal helper, not a book item.)
lemma aux_r4g_steerPsi_le_take (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    ∀ᵐ p ∂M.ν, 0 ≤ auxR4SteerPsi M τ ε K L p.1 p.2 ∧
      auxR4SteerPsi M τ ε K L p.1 p.2 ≤ M.G (p.1 - M.c) - M.G (-M.d) := by
  have hae := aux_r4g_steer_ae hM hG hU ht (K := K) hε hL
  have hkb := aux_r4_G_rule_bounds hM hG ht
  filter_upwards [hae, hkb] with p hp hk
  obtain ⟨h1, -⟩ := hp
  have hk0 : 0 ≤ M.G (p.1 - M.c) - M.G (-M.d) := by linarith [hk.1, hk.2]
  unfold auxR4SteerPsi
  split_ifs
  · refine ⟨h1, ?_⟩
    unfold auxR4Bonus
    split_ifs
    · exact (min_le_left _ _).trans (by linarith [hk.2])
    · exact hk0
  · exact ⟨le_rfl, hk0⟩

-- (Internal helper, not a book item.)
lemma aux_r4g_steerPsi_mono (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {ε ε' K K' L : ℝ} (hε' : 0 ≤ ε') (hεε : ε' ≤ ε) (hKK : K ≤ K') (hL : 0 ≤ L) :
    ∀ᵐ p ∂M.ν, auxR4SteerPsi M τ ε K L p.1 p.2 ≤ auxR4SteerPsi M τ ε' K' L p.1 p.2 := by
  have hae := aux_r4g_steer_ae hM hG hU ht (K := K') hε' hL
  filter_upwards [hae] with p hp
  obtain ⟨h1, -⟩ := hp
  unfold auxR4SteerPsi
  by_cases hxK : p.1 ≤ K
  · have hxK' : p.1 ≤ K' := hxK.trans hKK
    rw [if_pos hxK, if_pos hxK']
    by_cases hroom : ε * L ≤ M.U (M.d + p.1) - M.U (τ p.1 p.2)
    · have hroom' : ε' * L ≤ M.U (M.d + p.1) - M.U (τ p.1 p.2) :=
        (mul_le_mul_of_nonneg_right hεε hL).trans hroom
      have e1 : auxR4Bonus M τ ε L p.1 p.2 = min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) L := if_pos
          hroom
      have e2 : auxR4Bonus M τ ε' L p.1 p.2 = min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) L :=
        if_pos hroom'
      rw [e1, e2]
    · have e1 : auxR4Bonus M τ ε L p.1 p.2 = 0 := if_neg hroom
      rw [e1]
      exact h1
  · rw [if_neg hxK]
    split_ifs
    · exact h1
    · exact le_rfl

-- (Internal helper, not a book item.)
lemma aux_r4g_steerPsi_integrable (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    Integrable (fun p : ℝ × Y => auxR4SteerPsi M τ ε K L p.1 p.2 * M.f p.1 p.2 b) M.ν := by
  obtain ⟨-, hψ⟩ := aux_r4g_steer_aemeasurable hM hG hU ht hb hε hL
  have hae := aux_r4g_steer_ae hM hG hU ht (K := K) hε hL
  refine (hM.density b hb).1.bdd_mul hψ.aestronglyMeasurable (c := L) ?_
  filter_upwards [hae] with p hp
  obtain ⟨h1, h2, -⟩ := hp
  rw [Real.norm_eq_abs]
  unfold auxR4SteerPsi
  split_ifs
  · rw [abs_of_nonneg h1]; exact h2
  · simpa using hL

-- (Internal helper, not a book item.)
lemma aux_r4g_steerPsi_integral_le_light (hM : M.Standing) (hFa : M.FaNonpos)
    (hA : IsPreconnected M.A) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) {l : ℝ} (hl : l ∈ M.A)
    (hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 l) M.ν)
    {b : ℝ} (hb : b ∈ M.A) (hbl : b ≤ l) :
    ∫ p, auxR4SteerPsi M τ ε K L p.1 p.2 * M.f p.1 p.2 b ∂M.ν ≤
      ∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν := by
  have hcd : ∀ᵐ p ∂M.ν, M.c ≤ M.d + p.1 :=
    (ht.1 : ∀ᵐ p ∂M.ν, τ p.1 p.2 ∈ Icc M.c (M.d + p.1)).mono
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
  have hψi := aux_r4g_steerPsi_integrable hM hG hU ht hb (K := K) hε hL
  have h20 := aux_r4g_steerPsi_le_take hM hG hU ht (K := K) hε hL
  refine le_trans (integral_mono_ae hψi hintb ?_) hle
  filter_upwards [h20, hM.support b hb] with p hp hfp
  exact mul_le_mul_of_nonneg_right hp.2 hfp.le

-- (Internal helper, not a book item.)
lemma aux_r4g_steer_le_firstBest (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) :
    M.agentEU (auxR4Steer M τ ε K L) b ≤
      (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) + M.U M.c - M.V b := by
  obtain ⟨hcls, hrm, hrb⟩ := aux_r4g_steer_inClass hM hG hU ht hb hε hL hg
  have hri : Integrable
      (fun p : ℝ × Y => M.U (auxR4Steer M τ ε K L p.1 p.2) * M.f p.1 p.2 b) M.ν := hcls.2 b hb
  have hW : M.agentEU (auxR4Steer M τ ε K L) b =
      (∫ p, M.U (auxR4Steer M τ ε K L p.1 p.2) * M.f p.1 p.2 b ∂M.ν) - M.V b :=
    aux_gen_agentEU_eq hM hb hri
  rw [hW]
  have hdint : Integrable (fun p : ℝ × Y => M.U (M.d + p.1) * M.f p.1 p.2 b) M.ν :=
    (((hM.density b hb).1.const_mul (M.U M.c)).add (hg b hb)).congr
      (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
  have h1 : (∫ p, M.U (auxR4Steer M τ ε K L p.1 p.2) * M.f p.1 p.2 b ∂M.ν) ≤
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
lemma aux_r4g_steer_continuousOn_Icc (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    (hFa : M.FaNonpos) (hA : IsPreconnected M.A) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν)
    {l v : ℝ} (hl : l ∈ M.A) (hv : v ∈ M.A) (hlv : l < v) :
    ContinuousOn (M.agentEU (auxR4Steer M τ ε K L)) (Icc l v) := by
  have hQA : Icc l v ⊆ M.A := hA.Icc_subset hl hv
  have hM' : ({ M with A := Icc l v } : SignalModel Y).Standing :=
    aux_gen_restrict_standing hM hQA fun b hb => aux_gen_accPt_Icc hlv hb
  have hFa' : ({ M with A := Icc l v } : SignalModel Y).FaNonpos :=
    aux_gen_restrict_faNonpos hFa hQA
  obtain ⟨hgm, hgmono, hg0⟩ := aux_gen_gU_facts hM
  have hS : ∀ᵐ p ∂M.ν, p.1 ∈ {x | M.c ≤ M.d + x ∧ ∀ u ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U u} := by
    filter_upwards [ht.1, hU] with p h1 h2
    have h1' : τ p.1 p.2 ∈ Icc M.c (M.d + p.1) := h1
    exact ⟨h1'.1.trans h1'.2, h2⟩
  have hgc : ∀ b₀ ∈ Icc l v, ContinuousWithinAt
      (fun b => ∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) (Icc l v) b₀ :=
    fun b₀ hb₀ => aux_gen_truncation_continuousWithinAt (M := { M with A := Icc l v }) hM' hFa'
      isPreconnected_Icc ⟨hlv.le, le_rfl⟩ (fun b hb => hb.2) hS hgm hgmono hg0 (hg v hv) hb₀
  obtain ⟨hcls, hrm, hrb⟩ := aux_r4g_steer_inClass hM hG hU ht hl hε hL hg
  have key : ∀ b' ∈ Icc l v, M.agentEU (auxR4Steer M τ ε K L) b' =
      M.U M.c + (∫ p, (M.U (auxR4Steer M τ ε K L p.1 p.2) - M.U M.c) * M.f p.1 p.2 b' ∂M.ν) -
        M.V b' := by
    intro b' hb'
    have hb'A := hQA hb'
    have hri : Integrable
        (fun p : ℝ × Y => M.U (auxR4Steer M τ ε K L p.1 p.2) * M.f p.1 p.2 b') M.ν :=
      hcls.2 b' hb'A
    have hW : M.agentEU (auxR4Steer M τ ε K L) b' =
        (∫ p, M.U (auxR4Steer M τ ε K L p.1 p.2) * M.f p.1 p.2 b' ∂M.ν) - M.V b' :=
      aux_gen_agentEU_eq hM hb'A hri
    rw [hW]
    have : ∫ p, M.U (auxR4Steer M τ ε K L p.1 p.2) * M.f p.1 p.2 b' ∂M.ν =
        ∫ p, (M.U M.c * M.f p.1 p.2 b' +
          (M.U (auxR4Steer M τ ε K L p.1 p.2) - M.U M.c) * M.f p.1 p.2 b') ∂M.ν := by
      congr 1
      ext p
      ring
    have hi : Integrable
        (fun p : ℝ × Y => (M.U (auxR4Steer M τ ε K L p.1 p.2) - M.U M.c) * M.f p.1 p.2 b') M.ν :=
      (hri.sub ((hM.density b' hb'A).1.const_mul _)).congr
        (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
    rw [this, integral_add ((hM.density b' hb'A).1.const_mul _) hi, integral_const_mul,
      (hM.density b' hb'A).2, mul_one]
  intro b hb
  have hbA := hQA hb
  have hc1 : ContinuousWithinAt
      (fun b => ∫ p, (M.U (auxR4Steer M τ ε K L p.1 p.2) - M.U M.c) * M.f p.1 p.2 b ∂M.ν)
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
lemma aux_r4g_steer_gain_room (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) :
    ∫ p, (M.U (auxR4Steer M τ ε K L p.1 p.2) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b ∂M.ν ≤
      ε * ∫ p, auxR4SteerPsi M τ ε K L p.1 p.2 * M.f p.1 p.2 b ∂M.ν +
        ∫ p in Prod.fst ⁻¹' Ioi K, (M.U (M.d + p.1) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b ∂M.ν := by
  obtain ⟨hcls, -, -⟩ := aux_r4g_steer_inClass hM hG hU ht hb hε hL hg
  have hae := aux_r4g_steer_ae hM hG hU ht (K := K) hε hL
  have hfb := (hM.density b hb).1
  have hUri : Integrable
      (fun p : ℝ × Y => M.U (auxR4Steer M τ ε K L p.1 p.2) * M.f p.1 p.2 b) M.ν := hcls.2 b hb
  have hUti : Integrable (fun p : ℝ × Y => M.U (τ p.1 p.2) * M.f p.1 p.2 b) M.ν := ht.2 b hb
  have hdiff : Integrable
      (fun p : ℝ × Y => (M.U (auxR4Steer M τ ε K L p.1 p.2) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b) M.ν
          :=
    (hUri.sub hUti).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
  have hψi := aux_r4g_steerPsi_integrable hM hG hU ht hb (K := K) hε hL
  have hS : MeasurableSet (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)) :=
    measurable_fst measurableSet_Ioi
  have hroomi : Integrable
      (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b) M.ν :=
    ((hg b hb).sub (hUti.sub (hfb.const_mul (M.U M.c)))).congr
      (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
  have hind : Integrable ((Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)).indicator
      (fun p => (M.U (M.d + p.1) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b)) M.ν := hroomi.indicator hS
  have e : ε * ∫ p, auxR4SteerPsi M τ ε K L p.1 p.2 * M.f p.1 p.2 b ∂M.ν +
      ∫ p in Prod.fst ⁻¹' Ioi K, (M.U (M.d + p.1) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b ∂M.ν =
      ∫ p, (ε * (auxR4SteerPsi M τ ε K L p.1 p.2 * M.f p.1 p.2 b) +
        (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)).indicator
          (fun p => (M.U (M.d + p.1) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b) p) ∂M.ν := by
    rw [integral_add (hψi.const_mul ε) hind, integral_const_mul, integral_indicator hS]
  rw [e]
  refine integral_mono_ae hdiff ((hψi.const_mul ε).add hind) ?_
  filter_upwards [hae] with p hp
  obtain ⟨-, -, -, -, -, h6, -⟩ := hp
  rw [h6]
  unfold auxR4SteerPsi
  by_cases hxK : p.1 ≤ K
  · have hnot : p ∉ (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)) := fun h =>
      (not_lt.2 hxK) (by simpa using h)
    rw [Set.indicator_of_notMem hnot, if_pos hxK, if_pos hxK]
    have : (M.U (τ p.1 p.2) + ε * auxR4Bonus M τ ε L p.1 p.2 - M.U (τ p.1 p.2)) * M.f p.1 p.2 b =
        ε * (auxR4Bonus M τ ε L p.1 p.2 * M.f p.1 p.2 b) := by ring
    rw [this, add_zero]
  · have hmem : p ∈ (Prod.fst ⁻¹' Ioi K : Set (ℝ × Y)) := by simpa using not_le.1 hxK
    rw [Set.indicator_of_mem hmem, if_neg hxK, if_neg hxK, zero_mul, mul_zero, zero_add]

-- (Internal helper, not a book item.)
theorem aux_r4g_principal_integrable_core (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {B : ℝ} (hcmp : ∀ ε K L b : ℝ, M.IsFeasible (auxR4Steer M τ ε K L) b →
      M.principalEU (auxR4Steer M τ ε K L) b ≤ B) {a' : ℝ}
    (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU τ) M.A a')
    (hIR : M.Hbar ≤ M.agentEU τ a')
    {l : ℝ} (hl : l ∈ M.A) (hla : l < a')
    (hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 l) M.ν)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν)
    {v : ℝ} (hv : v ∈ M.A) (hav : a' ≤ v) {L : ℕ}
    (hL1 : B - M.G (-M.d) + 1 <
      ∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν)
    (hL2 : (∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν) + 3 <
      ∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν)
    {εmax Kmin : ℝ} (hεmax : 0 < εmax)
    (hhigh : ∀ ε' K' : ℝ, 0 < ε' → ε' ≤ εmax → Kmin ≤ K' → ∀ b ∈ M.A, v < b →
      M.agentEU (auxR4Steer M τ ε' K' L) b <
        M.agentEU (auxR4Steer M τ ε' K' L) a') :
    False := by
  have ha' : a' ∈ M.A := hmax.1
  have hlv : l < v := hla.trans_le hav
  have hQA : Icc l v ⊆ M.A := hA.Icc_subset hl hv
  have ha'Q : a' ∈ Icc l v := ⟨hla.le, hav⟩
  have hcd : ∀ᵐ p ∂M.ν, M.c ≤ M.d + p.1 :=
    (ht.1 : ∀ᵐ p ∂M.ν, τ p.1 p.2 ∈ Icc M.c (M.d + p.1)).mono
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
  have hlim0 := aux_r4g_steer_tendsto hM hG hU ht (ε := fun n : ℕ => 1 / ((n : ℝ) + 1))
    (K := fun n : ℕ => (n : ℝ)) hL0 hε00 hε0t hK0
  have hψm0 : ∀ n : ℕ, AEStronglyMeasurable
      (fun p : ℝ × Y => auxR4SteerPsi M τ (1 / ((n : ℝ) + 1)) n L p.1 p.2) M.ν := fun n =>
    (aux_r4g_steer_aemeasurable hM hG hU ht ha' (K := (n : ℝ)) (L := (L : ℝ))
      (hε00 n) hL0).2.aestronglyMeasurable
  have hψb0 : ∀ n : ℕ, ∀ᵐ p ∂M.ν, |auxR4SteerPsi M τ (1 / ((n : ℝ) + 1)) n L p.1 p.2| ≤ L := by
    intro n
    filter_upwards [aux_r4g_steer_ae hM hG hU ht (K := (n : ℝ)) (L := (L : ℝ)) (hε00 n) hL0]
      with p hp
    unfold auxR4SteerPsi
    split_ifs
    · rw [abs_of_nonneg hp.1]; exact hp.2.1
    · simp
  have hB0 : Tendsto (fun n : ℕ => ∫ p, auxR4SteerPsi M τ (1 / ((n : ℝ) + 1)) n L p.1 p.2 *
      M.f p.1 p.2 a' ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν)) :=
    aux_gen_tendsto_integral_moving (fun _ => hfa) hfa (fun _ => hf0 a' ha') (fun _ => rfl)
      (Eventually.of_forall fun p => tendsto_const_nhds) hψm0 hψb0 (hlim0.mono fun p hp => hp.1)
  obtain ⟨n₀, hn₀⟩ := (hB0.eventually_const_lt (show
    (∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν) + 2 <
      ∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν by
        linarith)).exists
  obtain ⟨ε₀, hε₀pos, hn₀⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν) + 2 <
        ∫ p, auxR4SteerPsi M τ ε₀ n₀ L p.1 p.2 * M.f p.1 p.2 a' ∂M.ν :=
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
      ∫ p, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 * M.f p.1 p.2 a' ∂M.ν := by
    intro n
    refine lt_of_lt_of_le hn₀ (integral_mono_ae ?_ ?_ ?_)
    · exact aux_r4g_steerPsi_integrable hM hG hU ht ha' (K := (n₀ : ℝ)) hε₀pos.le hL0
    · exact aux_r4g_steerPsi_integrable hM hG hU ht ha' (K := (K n : ℝ)) (hε0 n) hL0
    · have hmono := aux_r4g_steerPsi_mono hM hG hU ht (ε := ε₀) (ε' := ε n) (K := (n₀ : ℝ))
        (K' := (K n : ℝ)) (L := (L : ℝ)) (hε0 n) (hεle₀ n) (Nat.cast_le.2 (hKn₀ n)) hL0
      filter_upwards [hmono, hf0 a' ha'] with p hp hfp
      exact mul_le_mul_of_nonneg_right hp hfp
  have hcls := fun n => aux_r4g_steer_inClass hM hG hU ht ha' (K := (K n : ℝ))
    (L := (L : ℝ)) (hε0 n) hL0 hg
  have hgain := fun n (b' : ℝ) (hb' : b' ∈ M.A) =>
    aux_r4g_steer_gain_bounds hM hG hU ht hb' (K := (K n : ℝ)) (L := (L : ℝ)) (hε0 n)
      hL0 hg
  have hae := fun n => aux_r4g_steer_ae hM hG hU ht (K := (K n : ℝ)) (L := (L : ℝ)) (hε0 n) hL0
  have hψ0 : ∀ n, ∀ b' ∈ M.A,
      0 ≤ ∫ p, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 * M.f p.1 p.2 b' ∂M.ν := by
    intro n b' hb'
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae n, hf0 b' hb'] with p hp hfp
    refine mul_nonneg ?_ hfp
    unfold auxR4SteerPsi
    split_ifs
    · exact hp.1
    · exact le_rfl
  have hWta' : ∀ n, M.agentEU τ a' ≤
      M.agentEU (auxR4Steer M τ (ε n) (K n) L) a' := by
    intro n
    obtain ⟨h1, h2, -⟩ := hgain n a' ha'
    have := mul_nonneg (hε0 n) (hψ0 n a' ha')
    linarith
  -- the bottom is deterred by the steering bonus itself: below the light action l the bonus is
  -- worth at most Λ_l, while at a' it is worth more than Λ_l + 2
  have hlow : ∀ n, ∀ b ∈ M.A, b < l →
      M.agentEU (auxR4Steer M τ (ε n) (K n) L) b <
        M.agentEU (auxR4Steer M τ (ε n) (K n) L) a' := by
    intro n b hb hbl
    obtain ⟨e1, l1, -⟩ := hgain n a' ha'
    obtain ⟨e2, -, u2⟩ := hgain n b hb
    have hΨb := aux_r4g_steerPsi_integral_le_light hM hFa hA hG hU ht (K := (K n : ℝ))
      (hε0 n) hL0 hl hlight hb hbl.le
    have htb := hUtail n b hb (hbl.le.trans (hla.le.trans hav))
    have hargt := hmax.2 b hb
    have h1 := mul_lt_mul_of_pos_left (hψa' n) (hεpos n)
    have h2 : ε n * ε n ≤ ε n * 1 := mul_le_mul_of_nonneg_left (hεle1 n) (hε0 n)
    have h3 : ε n * ∫ p, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 * M.f p.1 p.2 b ∂M.ν ≤
        ε n * ∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν :=
      mul_le_mul_of_nonneg_left hΨb (hε0 n)
    have hεn := hεpos n
    rw [mul_add] at h1
    rw [e1, e2]
    linarith
  -- the top is deterred by the hypothesis, at every admissible (ε, K)
  have hhigh' : ∀ n, ∀ b ∈ M.A, v < b →
      M.agentEU (auxR4Steer M τ (ε n) (K n) L) b <
        M.agentEU (auxR4Steer M τ (ε n) (K n) L) a' :=
    fun n b hb hvb => hhigh (ε n) (K n) (hεpos n) (hεleM n) (hKmin n) b hb hvb
  have hout : ∀ n, ∀ b ∈ M.A, b ∉ Icc l v →
      M.agentEU (auxR4Steer M τ (ε n) (K n) L) b <
        M.agentEU (auxR4Steer M τ (ε n) (K n) L) a' := by
    intro n b hb hbQ
    rw [mem_Icc, not_and_or, not_le, not_le] at hbQ
    rcases hbQ with h | h
    · exact hlow n b hb h
    · exact hhigh' n b hb h
  have hcont : ∀ n,
      ContinuousOn (M.agentEU (auxR4Steer M τ (ε n) (K n) L)) (Icc l v) :=
    fun n => aux_r4g_steer_continuousOn_Icc hM hV hFa hA hG hU ht (K := (K n : ℝ))
      (L := (L : ℝ)) (hε0 n) hL0 hg hl hv hlv
  have hbex : ∀ n : ℕ, ∃ b ∈ Icc l v,
      Rubinstein.Lecture03.IsArgmax
        (M.agentEU (auxR4Steer M τ (ε n) (K n) L)) M.A b :=
    fun n => aux_gen_exists_argmax_of_confined hQA isCompact_Icc ha'Q (hcont n) (hout n)
  choose b hbQ hbarg using hbex
  have hbA : ∀ n, b n ∈ M.A := fun n => hQA (hbQ n)
  have hfeas : ∀ n, M.IsFeasible (auxR4Steer M τ (ε n) (K n) L) (b n) := by
    intro n
    refine ⟨(hcls n).1, aux_r4g_steer_G_integrable hM hG hU ht (hbA n) (K := (K n : ℝ))
      (hε0 n) hL0, ?_, hbarg n⟩
    have := (hbarg n).2 a' ha'
    linarith [hWta' n, hIR]
  have hP := fun n => hcmp _ _ _ _ (hfeas n)
  have hsteer : ∀ n, ∫ p, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 * M.f p.1 p.2 a' ∂M.ν ≤
      (∫ p, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 * M.f p.1 p.2 (b n) ∂M.ν) + ε n := by
    intro n
    obtain ⟨e1, l1, -⟩ := hgain n a' ha'
    obtain ⟨e2, -, u2⟩ := hgain n (b n) (hbA n)
    have hargb := (hbarg n).2 a' ha'
    have hargt := hmax.2 (b n) (hbA n)
    have htail' := hUtail n (b n) (hbA n) (hbQ n).2
    have key : ε n * ∫ p, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 * M.f p.1 p.2 a' ∂M.ν ≤
        ε n * ((∫ p, auxR4SteerPsi M τ (ε n) (K n) L p.1 p.2 * M.f p.1 p.2 (b n) ∂M.ν) +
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
  have hlim := aux_r4g_steer_tendsto hM hG hU ht (ε := fun j => ε (φ j))
    (K := fun j => ((K (φ j) : ℕ) : ℝ)) hL0 (fun j => hε0 (φ j)) hεφ hKφ
  have hFint : ∀ j, Integrable (fun p : ℝ × Y => M.f p.1 p.2 (b (φ j))) M.ν := fun j =>
    (hM.density _ (hbA (φ j))).1
  have hF0 : ∀ j, ∀ᵐ p ∂M.ν, 0 ≤ M.f p.1 p.2 (b (φ j)) := fun j => hf0 _ (hbA (φ j))
  have hFint' : ∀ j, ∫ p, M.f p.1 p.2 (b (φ j)) ∂M.ν = ∫ p, M.f p.1 p.2 bb ∂M.ν := by
    intro j
    rw [(hM.density _ (hbA (φ j))).2, (hM.density bb hbbA).2]
  have hψm : ∀ j, AEStronglyMeasurable
      (fun p : ℝ × Y => auxR4SteerPsi M τ (ε (φ j)) (K (φ j)) L p.1 p.2) M.ν := fun j =>
    (aux_r4g_steer_aemeasurable hM hG hU ht ha' (K := (K (φ j) : ℝ)) (L := (L : ℝ))
      (hε0 (φ j)) hL0).2.aestronglyMeasurable
  have hψb : ∀ j, ∀ᵐ p ∂M.ν, |auxR4SteerPsi M τ (ε (φ j)) (K (φ j)) L p.1 p.2| ≤ L := by
    intro j
    filter_upwards [hae (φ j)] with p hp
    unfold auxR4SteerPsi
    split_ifs
    · rw [abs_of_nonneg hp.1]; exact hp.2.1
    · simp
  have hA' : Tendsto (fun j => ∫ p, auxR4SteerPsi M τ (ε (φ j)) (K (φ j)) L p.1 p.2 *
      M.f p.1 p.2 (b (φ j)) ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν)) :=
    aux_gen_tendsto_integral_moving hFint (hM.density bb hbbA).1 hF0 hFint'
      (Eventually.of_forall hdens) hψm hψb (hlim.mono fun p hp => hp.1)
  have hB' : Tendsto (fun j => ∫ p, auxR4SteerPsi M τ (ε (φ j)) (K (φ j)) L p.1 p.2 *
      M.f p.1 p.2 a' ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν)) :=
    aux_gen_tendsto_integral_moving (fun _ => hfa) hfa (fun _ => hf0 a' ha') (fun _ => rfl)
      (Eventually.of_forall fun p => tendsto_const_nhds) hψm hψb (hlim.mono fun p hp => hp.1)
  have hκm : ∀ j, AEStronglyMeasurable (fun p : ℝ × Y =>
      min (M.G (p.1 - auxR4Steer M τ (ε (φ j)) (K (φ j)) L p.1 p.2) - M.G (-M.d))
        (L : ℝ)) M.ν := by
    intro j
    obtain ⟨hr, -⟩ := aux_r4g_steer_aemeasurable hM hG hU ht ha' (K := (K (φ j) : ℝ))
      (L := (L : ℝ)) (hε0 (φ j)) hL0
    exact ((((aux_continuous_G hM).comp_aestronglyMeasurable
      (measurable_fst.aemeasurable.sub hr).aestronglyMeasurable).aemeasurable.sub
        aemeasurable_const).min aemeasurable_const).aestronglyMeasurable
  have hκb : ∀ j, ∀ᵐ p ∂M.ν,
      |min (M.G (p.1 - auxR4Steer M τ (ε (φ j)) (K (φ j)) L p.1 p.2) - M.G (-M.d))
        (L : ℝ)| ≤ L := by
    intro j
    filter_upwards [hae (φ j)] with p hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hp
    rw [abs_of_nonneg (le_min h11 hL0)]
    exact min_le_right _ _
  have hC' : Tendsto (fun j => ∫ p,
      min (M.G (p.1 - auxR4Steer M τ (ε (φ j)) (K (φ j)) L p.1 p.2) - M.G (-M.d)) (L : ℝ) *
        M.f p.1 p.2 (b (φ j)) ∂M.ν) atTop
      (𝓝 (∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν)) :=
    aux_gen_tendsto_integral_moving hFint (hM.density bb hbbA).1 hF0 hFint'
      (Eventually.of_forall hdens) hκm hκb (hlim.mono fun p hp => hp.2)
  have hΨle : (∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν) ≤
      ∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν := by
    have := le_of_tendsto_of_tendsto' hB' (hA'.add hεφ) fun j => hsteer (φ j)
    rwa [add_zero] at this
  have hev := hC'.eventually_const_lt (show
    (∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν) - 1 <
      ∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 bb ∂M.ν by linarith)
  obtain ⟨j, hj⟩ := hev.exists
  have hPge := aux_r4g_steer_principal_ge hM hG hU ht (hbA (φ j)) (K := (K (φ j) : ℝ))
    (L := (L : ℝ)) (hε0 (φ j)) hL0
  have hPj := hP (φ j)
  linarith

-- (Internal helper, not a book item.)
lemma aux_r4g_steer_agentEU_ge (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) :
    M.agentEU τ b ≤ M.agentEU (auxR4Steer M τ ε K L) b := by
  obtain ⟨e1, l1, -⟩ := aux_r4g_steer_gain_bounds hM hG hU ht hb hε hL hg
  have hf0 : ∀ᵐ p ∂M.ν, 0 ≤ M.f p.1 p.2 b := (hM.support b hb).mono fun p hp => hp.le
  have hψ0 : 0 ≤ ∫ p, auxR4SteerPsi M τ ε K L p.1 p.2 * M.f p.1 p.2 b ∂M.ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [aux_r4g_steerPsi_le_take hM hG hU ht (K := K) hε hL, hf0] with p hp hfp
    exact mul_nonneg hp.1 hfp
  have := mul_nonneg hε hψ0
  linarith

-- (Internal helper, not a book item.)
lemma aux_r4g_steerPsi_integral_le (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {b : ℝ} (hb : b ∈ M.A) {ε K L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    ∫ p, auxR4SteerPsi M τ ε K L p.1 p.2 * M.f p.1 p.2 b ∂M.ν ≤ L := by
  have := integral_mono_ae (aux_r4g_steerPsi_integrable hM hG hU ht hb (K := K) hε hL)
    ((hM.density b hb).1.const_mul L) (by
      filter_upwards [aux_r4g_steer_ae hM hG hU ht (K := K) hε hL, hM.support b hb] with p hp hfp
      obtain ⟨-, h2, -⟩ := hp
      refine mul_le_mul_of_nonneg_right ?_ hfp.le
      unfold auxR4SteerPsi
      split_ifs
      · exact h2
      · exact hL)
  rwa [integral_const_mul, (hM.density b hb).2, mul_one] at this

-- (Internal helper, not a book item.)
lemma aux_r4g_truncation_level_of_heavy (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {a' : ℝ} (ha' : a' ∈ M.A)
    (hnot : ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - τ p.1 p.2) * M.f p.1 p.2 a') M.ν) (B : ℝ) :
    ∃ L : ℕ, B < ∫ p, min (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) (L : ℝ) * M.f p.1 p.2 a' ∂M.ν := by
  have hfa := (hM.density a' ha').1
  have hf0 : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => M.f p.1 p.2 a' :=
    (hM.support a' ha').mono fun p hp => hp.le
  have hkb := aux_r4_G_rule_bounds hM hG ht
  have hk0 : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => M.G (p.1 - τ p.1 p.2) - M.G (-M.d) :=
    hkb.mono fun p hp => by
      change (0 : ℝ) ≤ M.G (p.1 - τ p.1 p.2) - M.G (-M.d)
      linarith [hp.1]
  have hkm : AEStronglyMeasurable (fun p : ℝ × Y => M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) M.ν :=
    ((aux_continuous_G hM).comp_aestronglyMeasurable
      (measurable_fst.aemeasurable.sub
        (aux_gen_aemeasurable_rule hM hU (σ := τ) ht ha')).aestronglyMeasurable).sub
      aestronglyMeasurable_const
  have hknot : ¬ Integrable
      (fun p : ℝ × Y => (M.G (p.1 - τ p.1 p.2) - M.G (-M.d)) * M.f p.1 p.2 a') M.ν := fun h =>
    hnot ((h.add (hfa.const_mul (M.G (-M.d)))).congr
      (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring))
  exact aux_gen_exists_truncation_level hkm hk0 hfa hf0 hknot B

-- (Internal helper, not a book item.)
theorem aux_r4g_principal_integrable_confined (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {B : ℝ} (hcmp : ∀ ε K L b : ℝ, M.IsFeasible (auxR4Steer M τ ε K L) b →
      M.principalEU (auxR4Steer M τ ε K L) b ≤ B) {a' : ℝ}
    (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU τ) M.A a')
    (hIR : M.Hbar ≤ M.agentEU τ a')
    {l : ℝ} (hl : l ∈ M.A) (hla : l < a')
    (hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 l) M.ν)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν)
    {v : ℝ} (hv : v ∈ M.A) (hav : a' ≤ v)
    (hcoer : ∀ b ∈ M.A, v < b →
      (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) + M.U M.c - M.V b <
        M.agentEU τ a') :
    Integrable (fun p : ℝ × Y => M.G (p.1 - τ p.1 p.2) * M.f p.1 p.2 a') M.ν := by
  by_contra hnot
  have ha' : a' ∈ M.A := hmax.1
  obtain ⟨L, hL⟩ := aux_r4g_truncation_level_of_heavy hM hG hU ht ha' hnot
    (max (B - M.G (-M.d) + 1)
      ((∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν) + 3))
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine aux_r4g_principal_integrable_core hM hV hFa hA hG hU ht hcmp hmax hIR hl hla
    hlight hg hv hav (lt_of_le_of_lt (le_max_left _ _) hL) (lt_of_le_of_lt (le_max_right _ _) hL)
    (εmax := 1) (Kmin := 0) one_pos ?_
  intro ε' K' hε' _ _ b hb hvb
  have h1 := aux_r4g_steer_le_firstBest hM hG hU ht hb (K := K') (L := (L : ℝ)) hε'.le hL0 hg
  have h2 := hcoer b hb hvb
  have h3 := aux_r4g_steer_agentEU_ge hM hG hU ht ha' (K := K') (L := (L : ℝ)) hε'.le hL0 hg
  linarith

-- (Internal helper, not a book item.)
theorem aux_r4g_principal_integrable_gap (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {τ : ℝ → Y → ℝ} (ht : M.InClass τ)
    {B : ℝ} (hcmp : ∀ ε K L b : ℝ, M.IsFeasible (auxR4Steer M τ ε K L) b →
      M.principalEU (auxR4Steer M τ ε K L) b ≤ B) {a' : ℝ}
    (hmax : Rubinstein.Lecture03.IsArgmax (M.agentEU τ) M.A a')
    (hIR : M.Hbar ≤ M.agentEU τ a')
    {l : ℝ} (hl : l ∈ M.A) (hla : l < a')
    (hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 l) M.ν)
    (hg : ∀ b ∈ M.A,
      Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν)
    {v : ℝ} (hv : v ∈ M.A) (hav : a' ≤ v) {K₀ δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ b ∈ M.A, v < b → M.agentEU τ b +
      ∫ p in Prod.fst ⁻¹' Ioi K₀, (M.U (M.d + p.1) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b ∂M.ν ≤
        M.agentEU τ a' - δ) :
    Integrable (fun p : ℝ × Y => M.G (p.1 - τ p.1 p.2) * M.f p.1 p.2 a') M.ν := by
  by_contra hnot
  have ha' : a' ∈ M.A := hmax.1
  obtain ⟨L, hL⟩ := aux_r4g_truncation_level_of_heavy hM hG hU ht ha' hnot
    (max (B - M.G (-M.d) + 1)
      ((∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 l ∂M.ν) + 3))
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine aux_r4g_principal_integrable_core hM hV hFa hA hG hU ht hcmp hmax hIR hl hla
    hlight hg hv hav (lt_of_le_of_lt (le_max_left _ _) hL) (lt_of_le_of_lt (le_max_right _ _) hL)
    (εmax := δ / (2 * ((L : ℝ) + 1))) (Kmin := K₀) (by positivity) ?_
  intro ε' K' hε' hε'M hK' b hb hvb
  obtain ⟨e2, -, -⟩ := aux_r4g_steer_gain_bounds hM hG hU ht hb (K := K') (L := (L : ℝ)) hε'.le
    hL0 hg
  have u2 := aux_r4g_steer_gain_room hM hG hU ht hb (K := K') (L := (L : ℝ)) hε'.le hL0 hg
  have hΨL := aux_r4g_steerPsi_integral_le hM hG hU ht hb (K := K') (L := (L : ℝ)) hε'.le hL0
  have hroom0 : 0 ≤ᵐ[M.ν] fun p : ℝ × Y => (M.U (M.d + p.1) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b := by
    filter_upwards [aux_r4g_steer_ae hM hG hU ht (K := K') hε'.le hL0, hM.support b hb]
      with p hp hfp
    obtain ⟨-, -, -, -, -, -, -, h8, h9, -, -⟩ := hp
    exact mul_nonneg (by linarith) hfp.le
  have hUti : Integrable (fun p : ℝ × Y => M.U (τ p.1 p.2) * M.f p.1 p.2 b) M.ν := ht.2 b hb
  have hroomi : Integrable
      (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b) M.ν :=
    ((hg b hb).sub (hUti.sub ((hM.density b hb).1.const_mul (M.U M.c)))).congr
      (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
  have htail : ∫ p in Prod.fst ⁻¹' Ioi K', (M.U (M.d + p.1) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b ∂M.ν
      ≤
      ∫ p in Prod.fst ⁻¹' Ioi K₀, (M.U (M.d + p.1) - M.U (τ p.1 p.2)) * M.f p.1 p.2 b ∂M.ν :=
    setIntegral_mono_set hroomi.integrableOn (ae_restrict_of_ae hroom0)
      (HasSubset.Subset.eventuallyLE (preimage_mono (Ioi_subset_Ioi hK')))
  have hg1 := hgap b hb hvb
  have h3 := aux_r4g_steer_agentEU_ge hM hG hU ht ha' (K := K') (L := (L : ℝ)) hε'.le hL0 hg
  have hεL : ε' * ∫ p, auxR4SteerPsi M τ ε' K' L p.1 p.2 * M.f p.1 p.2 b ∂M.ν ≤ ε' * L :=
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

end R4Steer

namespace AuxR4Setup

variable {σ₀ : ℝ → Y → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR4Setup M σ₀ a D)
include H

-- (Internal helper, not a book item.)
lemma mrs_gain_side (hG : M.PrincipalMarginalUtilityPos) :
    (0 ≤ᵐ[M.ν] fun p : ℝ × Y => auxR4Mrs M σ₀ p * (M.U (σ₀ p.1 p.2) - M.U M.c) * M.f p.1 p.2 a) ∧
    AEStronglyMeasurable
      (fun p : ℝ × Y => auxR4Mrs M σ₀ p * (M.U (σ₀ p.1 p.2) - M.U M.c) * M.f p.1 p.2 a) M.ν ∧
    ∀ n, IntegrableOn
      (fun p : ℝ × Y => auxR4Mrs M σ₀ p * (M.U (σ₀ p.1 p.2) - M.U M.c) * M.f p.1 p.2 a)
      (auxR4Good M σ₀ a D n) M.ν := by
  have hM := H.std
  refine ⟨?_, ?_, fun n => ?_⟩
  · filter_upwards [H.cls.1, H.band, hG, H.hU, hM.support a H.haA] with p hp hb hGp hUp hfp
    have hp' : σ₀ p.1 p.2 ∈ Icc M.c (M.d + p.1) := hp
    have hU'pos : 0 < deriv M.U (σ₀ p.1 p.2) := aux_deriv_U_pos hM hUp ⟨hp'.1, hb.2⟩
    have hG'pos : 0 < deriv M.G (p.1 - σ₀ p.1 p.2) := hGp (σ₀ p.1 p.2) hp'
    have hUmono : M.U M.c ≤ M.U (σ₀ p.1 p.2) :=
      (aux_strictMonoOn_U hM hUp).monotoneOn ⟨le_refl _, hp'.1.trans hp'.2⟩ hp' hp'.1
    have hm0 : 0 ≤ auxR4Mrs M σ₀ p := div_nonneg hG'pos.le hU'pos.le
    exact mul_nonneg (mul_nonneg hm0 (by linarith)) hfp.le
  · exact ((H.aemeas_mrs.mul (((aux_continuous_U hM).measurable.comp_aemeasurable
      H.hsm).sub_const _)).aestronglyMeasurable).mul (H.aestr_f H.haA)
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := M.c)
      (b := M.d + ((n : ℝ) + 1))).exists_bound_of_continuousOn (aux_continuous_U hM).continuousOn
    have hbd : ∀ᵐ p ∂(M.ν.restrict (auxR4Good M σ₀ a D n)),
        ‖auxR4Mrs M σ₀ p * (M.U (σ₀ p.1 p.2) - M.U M.c)‖ ≤ ((n : ℝ) + 1) * (C + |M.U M.c|) := by
      filter_upwards [ae_restrict_mem₀ (H.good_null n),
        ae_restrict_of_ae (H.cls.1 : ∀ᵐ p ∂M.ν, σ₀ p.1 p.2 ∈ Icc M.c (M.d + p.1))]
        with p hp hpI
      have hpI' : σ₀ p.1 p.2 ∈ Icc M.c (M.d + p.1) := hpI
      have hx : p.1 ≤ (n : ℝ) + 1 := (abs_le.1 hp.1).2
      have hUs : ‖M.U (σ₀ p.1 p.2)‖ ≤ C := hC _ ⟨hpI'.1, by linarith [hpI'.2]⟩
      rw [norm_mul]
      have h1 : ‖auxR4Mrs M σ₀ p‖ ≤ (n : ℝ) + 1 := by
        rw [Real.norm_eq_abs]; exact hp.2.2.2.2.1
      have h2 : ‖M.U (σ₀ p.1 p.2) - M.U M.c‖ ≤ C + |M.U M.c| := by
        calc ‖M.U (σ₀ p.1 p.2) - M.U M.c‖ ≤ ‖M.U (σ₀ p.1 p.2)‖ + ‖M.U M.c‖ := norm_sub_le _ _
          _ ≤ C + |M.U M.c| := by rw [Real.norm_eq_abs (M.U M.c)]; linarith
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    exact Integrable.bdd_mul (H.std.density a H.haA).1.restrict
      ((H.aemeas_mrs.mul (((aux_continuous_U hM).measurable.comp_aemeasurable
        H.hsm).sub_const _)).aestronglyMeasurable.restrict) hbd

-- (Internal helper, not a book item.)
lemma mrs_gain_unbounded (hG : M.PrincipalMarginalUtilityPos)
    (hnot : ¬ Integrable (fun p : ℝ × Y =>
      auxR4Mrs M σ₀ p * (M.U (σ₀ p.1 p.2) - M.U M.c) * M.f p.1 p.2 a) M.ν) (B : ℝ) :
    ∃ n, B < ∫ p in auxR4Good M σ₀ a D n,
      auxR4Mrs M σ₀ p * (M.U (σ₀ p.1 p.2) - M.U M.c) * M.f p.1 p.2 a ∂M.ν := by
  obtain ⟨h0, hm, hint⟩ := H.mrs_gain_side hG
  exact aux_gen_setIntegral_unbounded hm h0 hnot H.good_mono H.good_null H.good_cover hint B

end AuxR4Setup

end SignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y₁ Y₂ : Type*} [MeasurableSpace (Y₁ × Y₂)] {M : SignalModel (Y₁ × Y₂)}

-- (Internal helper, not a book item.)
lemma aux_r4_sigma_algebra (hM : M.Standing) {a' : ℝ} (ha' : a' ∈ M.A) :
    ∃ 𝒢 : MeasurableSpace (ℝ × (Y₁ × Y₂)), 𝒢 ≤ Prod.instMeasurableSpace ∧
      Measurable[𝒢] (Prod.fst : ℝ × (Y₁ × Y₂) → ℝ) ∧
      (∀ b ∈ M.A, AEStronglyMeasurable[𝒢] (fun p => M.f p.1 p.2 b / M.f p.1 p.2 a') M.ν) ∧
      (IsNoninformativeGiven M.A M.ν M.f → ∀ F : ℝ × (Y₁ × Y₂) → ℝ, StronglyMeasurable[𝒢] F →
        ∃ κ : ℝ × Y₁ → ℝ, ∀ᵐ p ∂M.ν, F p = κ (p.1, p.2.1)) := by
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
  set ρ : ℝ → ℝ × (Y₁ × Y₂) → ℝ := fun b p => M.f p.1 p.2 b / M.f p.1 p.2 a' with hρ
  have hρm : ∀ k, AEMeasurable (ρ (e k)) M.ν := fun k =>
    (hM.density (e k) (heA k)).1.aemeasurable.div (hM.density a' ha').1.aemeasurable
  set ρ' : ℕ → ℝ × (Y₁ × Y₂) → ℝ := fun k => (hρm k).mk with hρ'
  have hρ'm : ∀ k, Measurable (ρ' k) := fun k => (hρm k).measurable_mk
  have hρ'e : ∀ k, ρ (e k) =ᵐ[M.ν] ρ' k := fun k => (hρm k).ae_eq_mk
  set T : ℝ × (Y₁ × Y₂) → ℝ × (ℕ → ℝ) := fun p => (p.1, fun k => ρ' k p) with hT
  have hTm : Measurable T := measurable_fst.prodMk (measurable_pi_lambda _ hρ'm)
  refine ⟨MeasurableSpace.comap T inferInstance, hTm.comap_le, ?_, ?_, ?_⟩
  · have h1 : Measurable[MeasurableSpace.comap T inferInstance]
        (fun p : ℝ × (Y₁ × Y₂) => (T p).1) :=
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
          (fun p : ℝ × (Y₁ × Y₂) => (T p).2 (nj j)) :=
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
  · rintro ⟨h, g, hgh⟩ F hF
    obtain ⟨κ₀, -, hκ₀⟩ := hF.exists_eq_measurable_comp
    refine ⟨fun z => κ₀ (z.1, fun k => h z.1 z.2 (e k) / h z.1 z.2 a'), ?_⟩
    have hall : ∀ᵐ p ∂M.ν, ∀ k, ρ (e k) p = ρ' k p := ae_all_iff.2 hρ'e
    have hfac : ∀ᵐ p ∂M.ν, ∀ k, M.f p.1 p.2 (e k) = h p.1 p.2.1 (e k) * g p.1 p.2.1 p.2.2 :=
      ae_all_iff.2 fun k => hgh (e k) (heA k)
    filter_upwards [hall, hfac, hgh a' ha', hM.support a' ha'] with p hp hpk hpa hpos
    rw [hκ₀]
    simp only [Function.comp, hT]
    congr 2
    funext k
    rw [← hp k]
    simp only [hρ]
    rw [hpk k, hpa]
    have hg : g p.1 p.2.1 p.2.2 ≠ 0 := by
      intro h0; rw [hpa, h0, mul_zero] at hpos; exact lt_irrefl _ hpos
    have hh : h p.1 p.2.1 a' ≠ 0 := by
      intro h0; rw [hpa, h0, zero_mul] at hpos; exact lt_irrefl _ hpos
    field_simp


-- (Internal helper, not a book item.)
lemma aux_r4_steer_given (t : ℝ → Y₁ → ℝ) (ε K L : ℝ) :
    auxR4Steer M (payoffAndFirst t) ε K L =
      payoffAndFirst (fun x y₁ => auxGenSteer M (fun x' => t x' y₁) ε K L x) := by
  funext x y
  rfl

-- (Internal helper, not a book item.)
lemma aux_r4_steer_cmp {s : ℝ → Y₁ → ℝ} {a : ℝ} (hsb : M.IsSecondBestGiven s a)
    (t : ℝ → Y₁ → ℝ) :
    ∀ ε K L b : ℝ, M.IsFeasible (auxR4Steer M (payoffAndFirst t) ε K L) b →
      M.principalEU (auxR4Steer M (payoffAndFirst t) ε K L) b ≤
        M.principalEU (payoffAndFirst s) a := by
  intro ε K L b h
  rw [aux_r4_steer_given] at h ⊢
  exact hsb.2 _ _ h

-- (Internal helper, not a book item.)
lemma aux_r4_hasDerivAt_agentEU {s : ℝ → Y₁ → ℝ} {a : ℝ} (hinterior : a ∈ interior M.A)
    (hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBoundGiven s a) :
    HasDerivAt (M.agentEU (payoffAndFirst s)) 0 a := by
  obtain ⟨k, hk, r, hr, h1⟩ := hquad
  obtain ⟨K, hK, r', hr', h2⟩ := hquadlb
  have hA : M.A ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp hinterior
  have hball : Metric.closedBall a (min r r') ∈ 𝓝 a :=
    Metric.closedBall_mem_nhds a (lt_min hr hr')
  refine aux_gen_hasDerivAt_zero_of_sq (K := K) ?_
  filter_upwards [hA, hball] with b hbA hbB
  have hb : |b - a| ≤ min r r' := by simpa [Metric.mem_closedBall, Real.dist_eq] using hbB
  have e1 := h1 b hbA (hb.trans (min_le_left _ _))
  have e2 := h2 b hbA (hb.trans (min_le_right _ _))
  have hsq : 0 ≤ (b - a) ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

-- (Internal helper, not a book item.)
lemma aux_r4_integral_fa (hM : M.Standing) {s : ℝ → Y₁ → ℝ} {a : ℝ}
    (hinterior : a ∈ interior M.A) (hreg : M.DiffUnderIntegralAtGiven s a) :
    ∫ p, M.fa p.1 p.2 a ∂M.ν = 0 := by
  have hA : M.A ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp hinterior
  have h2 : HasDerivWithinAt (fun b => ∫ p, M.f p.1 p.2 b ∂M.ν) 0 M.A a :=
    (hasDerivWithinAt_const a M.A (1 : ℝ)).congr_of_mem (fun b hb => (hM.density b hb).2)
      (interior_subset hinterior)
  exact (uniqueDiffWithinAt_of_mem_nhds hA).eq_deriv _ hreg.2.2.2.2.1 h2

-- (Internal helper, not a book item.)
lemma aux_r4_agent_marginal (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    {s : ℝ → Y₁ → ℝ} {a : ℝ} (hsb : M.IsSecondBestGiven s a) (hinterior : a ∈ interior M.A)
    (hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBoundGiven s a)
    (hreg : M.DiffUnderIntegralAtGiven s a) :
    ∫ p, M.U (s p.1 p.2.1) * M.fa p.1 p.2 a ∂M.ν = derivWithin M.V M.A a := by
  have hA : M.A ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp hinterior
  have haA : a ∈ M.A := interior_subset hinterior
  have hW : ∀ b ∈ M.A, M.agentEU (payoffAndFirst s) b =
      (∫ p, M.U (s p.1 p.2.1) * M.f p.1 p.2 b ∂M.ν) - M.V b := fun b hb =>
    aux_gen_agentEU_eq hM hb (hsb.1.1.2 b hb)
  have hWd := (aux_r4_hasDerivAt_agentEU hinterior hquad hquadlb).hasDerivWithinAt
    (s := M.A)
  have hVd : HasDerivWithinAt M.V (derivWithin M.V M.A a) M.A a :=
    (hV a haA).1.hasDerivWithinAt
  have hsum : HasDerivWithinAt (fun b => M.agentEU (payoffAndFirst s) b + M.V b)
      (0 + derivWithin M.V M.A a) M.A a := hWd.add hVd
  have hcongr : HasDerivWithinAt (fun b => ∫ p, M.U (s p.1 p.2.1) * M.f p.1 p.2 b ∂M.ν)
      (0 + derivWithin M.V M.A a) M.A a :=
    hsum.congr_of_mem (fun b hb => by rw [hW b hb]; ring) haA
  have := (uniqueDiffWithinAt_of_mem_nhds hA).eq_deriv _ hreg.2.2.2.2.2.1 hcongr
  rw [this, zero_add]

-- (Internal helper, not a book item.)
lemma aux_r4_eq16Given_of_noninformativeGiven (hM : M.Standing)
    (hni : IsNoninformativeGiven M.A M.ν M.f) {a : ℝ} (hint : a ∈ interior M.A) :
    M.Eq16GivenAt a := by
  obtain ⟨h, g, hgh⟩ := hni
  have ha : a ∈ M.A := interior_subset hint
  obtain ⟨D, hDA, -, hAD⟩ := (IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  obtain ⟨b, hb, hblim⟩ := aux_gen_exists_seq_dense hint hAD
  have hall : ∀ᵐ p ∂M.ν, ∀ k, M.f p.1 p.2 (b k) = h p.1 p.2.1 (b k) * g p.1 p.2.1 p.2.2 :=
    ae_all_iff.2 fun k => hgh (b k) (hDA (hb k).1)
  refine ⟨fun x y₁ => limUnder atTop (fun k => (h x y₁ (b k) / h x y₁ a - 1) / (b k - a)), ?_⟩
  filter_upwards [hall, hgh a ha, hM.support a ha] with p hk hpa hpos
  have hd := ((hM.derivs_wellDefined a ha).2 p.1 p.2).1
  have hlim := (aux_gen_slope_tendsto hd (fun k => hDA (hb k).1) (fun k => (hb k).2)
    hblim).div_const (M.f p.1 p.2 a)
  have hg0 : g p.1 p.2.1 p.2.2 ≠ 0 := by
    intro h0; rw [hpa, h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hh0 : h p.1 p.2.1 a ≠ 0 := by
    intro h0; rw [hpa, h0, zero_mul] at hpos; exact lt_irrefl _ hpos
  have heq : (fun k => (M.f p.1 p.2 (b k) - M.f p.1 p.2 a) / (b k - a) / M.f p.1 p.2 a) =
      fun k => (h p.1 p.2.1 (b k) / h p.1 p.2.1 a - 1) / (b k - a) := by
    funext k
    have hbk : b k - a ≠ 0 := sub_ne_zero.2 (hb k).2
    rw [hk k, hpa]
    field_simp
  rw [heq] at hlim
  exact hlim.limUnder_eq.symm

-- (Internal helper, not a book item.)
lemma aux_r4_ratio_given (hM : M.Standing) (hni : IsNoninformativeGiven M.A M.ν M.f) {a : ℝ}
    (ha : a ∈ M.A) {D : Set ℝ} (hDA : D ⊆ M.A) (hDc : D.Countable) :
    ∃ H : ℝ → Y₁ → ℝ → ℝ, ∀ᵐ p ∂M.ν, ∀ b ∈ D,
      M.f p.1 p.2 b = H p.1 p.2.1 b * M.f p.1 p.2 a := by
  obtain ⟨h, g, hgh⟩ := hni
  refine ⟨fun x y₁ b => h x y₁ b / h x y₁ a, ?_⟩
  filter_upwards [(ae_ball_iff hDc).2 (fun b hb => hgh b (hDA hb)), hgh a ha, hM.support a ha]
    with p hD hpa hpos b hb
  have hh0 : h p.1 p.2.1 a ≠ 0 := by
    intro h0; rw [hpa, h0, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hg0 : g p.1 p.2.1 p.2.2 ≠ 0 := by
    intro h0; rw [hpa, h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  rw [hD b hb, hpa]
  field_simp

-- (Internal helper, not a book item.)
lemma aux_r4_good_given {s : ℝ → Y₁ → ℝ} {a : ℝ} {D : Set ℝ}
    (H : AuxR4Setup M (payoffAndFirst s) a D) (hni : IsNoninformativeGiven M.A M.ν M.f) :
    ∃ Good' : ℕ → Set (ℝ × Y₁), ∀ᵐ p ∂M.ν, ∀ n,
      (p ∈ auxR4Good M (payoffAndFirst s) a D n ↔ (p.1, p.2.1) ∈ Good' n) := by
  obtain ⟨hbar, hhbar⟩ := aux_r4_eq16Given_of_noninformativeGiven H.std hni H.int
  obtain ⟨Hr, hHr⟩ := aux_r4_ratio_given H.std hni H.haA H.DA H.Dc
  refine ⟨fun n => {q | |q.1| ≤ (n : ℝ) + 1 ∧ M.c + ((n : ℝ) + 1)⁻¹ ≤ s q.1 q.2 ∧
      s q.1 q.2 + ((n : ℝ) + 1)⁻¹ ≤ M.d + q.1 ∧
      ((n : ℝ) + 1)⁻¹ ≤ deriv M.U (s q.1 q.2 + ((n : ℝ) + 1)⁻¹) ∧
      |deriv M.G (q.1 - s q.1 q.2) / deriv M.U (s q.1 q.2)| ≤ (n : ℝ) + 1 ∧
      ∀ b ∈ D, |b - a| < ((n : ℝ) + 1)⁻¹ →
        |Hr q.1 q.2 b - 1 - hbar q.1 q.2 * (b - a)| ≤ ((n : ℝ) + 1) * (b - a) ^ 2}, ?_⟩
  filter_upwards [hhbar, hHr, H.std.support a H.haA] with p h16 hrat hpos n
  have hf0 : M.f p.1 p.2 a ≠ 0 := hpos.ne'
  have hfa : M.fa p.1 p.2 a = hbar p.1 p.2.1 * M.f p.1 p.2 a := by
    rw [← h16]; field_simp
  have key : ∀ b ∈ D, (|M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)| ≤
      ((n : ℝ) + 1) * (b - a) ^ 2 * M.f p.1 p.2 a ↔
      |Hr p.1 p.2.1 b - 1 - hbar p.1 p.2.1 * (b - a)| ≤ ((n : ℝ) + 1) * (b - a) ^ 2) := by
    intro b hb
    rw [hrat b hb, hfa]
    have e : Hr p.1 p.2.1 b * M.f p.1 p.2 a - M.f p.1 p.2 a -
        hbar p.1 p.2.1 * M.f p.1 p.2 a * (b - a) =
        (Hr p.1 p.2.1 b - 1 - hbar p.1 p.2.1 * (b - a)) * M.f p.1 p.2 a := by ring
    rw [e, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_iff_of_pos_right hpos
  simp only [auxR4Good, Set.mem_setOf_eq]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (forall₂_congr fun b hb => imp_congr_right fun _ => key b hb)))))

-- (Internal helper, not a book item.)
lemma aux_r4_fa_sign_sets (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    {s : ℝ → Y₁ → ℝ} {a : ℝ} (hsb : M.IsSecondBestGiven s a) (hinterior : a ∈ interior M.A)
    (hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBoundGiven s a)
    (hreg : M.DiffUnderIntegralAtGiven s a) (hni : IsNoninformativeGiven M.A M.ν M.f) :
    ∃ (E₁ E₂ : Set (ℝ × (Y₁ × Y₂))) (S₁ S₂ : Set (ℝ × Y₁)), MeasurableSet E₁ ∧
      MeasurableSet E₂ ∧ (∀ᵐ p ∂M.ν, (p ∈ E₁ ↔ (p.1, p.2.1) ∈ S₁) ∧
        (p ∈ E₂ ↔ (p.1, p.2.1) ∈ S₂)) ∧
      ∫ p in E₁, M.fa p.1 p.2 a ∂M.ν < 0 ∧ 0 < ∫ p in E₂, M.fa p.1 p.2 a ∂M.ν := by
  have haA : a ∈ M.A := interior_subset hinterior
  obtain ⟨hbar, hhbar⟩ := aux_r4_eq16Given_of_noninformativeGiven hM hni hinterior
  have hfaI := hreg.1
  set φ := hfaI.aemeasurable.mk with hφdef
  have hφm : Measurable φ := hfaI.aemeasurable.measurable_mk
  have hφe : (fun p : ℝ × (Y₁ × Y₂) => M.fa p.1 p.2 a) =ᵐ[M.ν] φ := hfaI.aemeasurable.ae_eq_mk
  have hφI : Integrable φ M.ν := hfaI.congr hφe
  have hφ0 : ∫ p, φ p ∂M.ν = 0 := by
    rw [← integral_congr_ae hφe]; exact aux_r4_integral_fa hM hinterior hreg
  have hFOC := aux_r4_agent_marginal hM hV hsb hinterior hquad hquadlb hreg
  have hVpos := (hV a haA).2
  --  is not almost everywhere zero
  have hnz : ¬ φ =ᵐ[M.ν] 0 := by
    intro h0
    have : ∫ p, M.U (s p.1 p.2.1) * M.fa p.1 p.2 a ∂M.ν = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hφe, h0] with p h1 h2
      simp only [Pi.zero_apply] at h2 ⊢
      rw [h1, h2, mul_zero]
    linarith
  have hnn : ¬ ∀ᵐ p ∂M.ν, 0 ≤ φ p := fun h =>
    hnz ((integral_eq_zero_iff_of_nonneg_ae h hφI).1 hφ0)
  have hnp : ¬ ∀ᵐ p ∂M.ν, φ p ≤ 0 := fun h => by
    have h' : 0 ≤ᵐ[M.ν] fun p => -φ p := h.mono fun p hp => by simp only [Pi.zero_apply]; linarith
    have h0' : ∫ p, -φ p ∂M.ν = 0 := by rw [integral_neg, hφ0, neg_zero]
    have := (integral_eq_zero_iff_of_nonneg_ae h' hφI.neg).1 h0'
    exact hnz (this.mono fun p hp => by simpa using hp)
  set E₁ : Set (ℝ × (Y₁ × Y₂)) := {p | φ p < 0} with hE₁
  set E₂ : Set (ℝ × (Y₁ × Y₂)) := {p | 0 < φ p} with hE₂
  have hE₁m : MeasurableSet E₁ := measurableSet_lt hφm measurable_const
  have hE₂m : MeasurableSet E₂ := measurableSet_lt measurable_const hφm
  have hνE₁ : 0 < M.ν E₁ := by
    rw [pos_iff_ne_zero]
    intro h
    apply hnn
    rw [ae_iff]
    simpa [hE₁, not_le] using h
  have hνE₂ : 0 < M.ν E₂ := by
    rw [pos_iff_ne_zero]
    intro h
    apply hnp
    rw [ae_iff]
    simpa [hE₂, not_le] using h
  refine ⟨E₁, E₂, {q | hbar q.1 q.2 < 0}, {q | 0 < hbar q.1 q.2}, hE₁m, hE₂m, ?_, ?_, ?_⟩
  · filter_upwards [hφe, hhbar, hM.support a haA] with p h1 h2 h3
    have hfa : M.fa p.1 p.2 a = hbar p.1 p.2.1 * M.f p.1 p.2 a := by
      rw [← h2]; field_simp
    simp only [hE₁, hE₂, Set.mem_setOf_eq]
    rw [← h1, hfa]
    exact ⟨⟨fun h => by nlinarith, fun h => mul_neg_of_neg_of_pos h h3⟩,
      ⟨fun h => by nlinarith, fun h => mul_pos h h3⟩⟩
  · rw [setIntegral_congr_ae hE₁m (hφe.mono fun p hp _ => hp)]
    have hpos : 0 < ∫ p in E₁, -φ p ∂M.ν := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (f := fun p => -φ p) _ hφI.neg.integrableOn]
      · have : Function.support (fun p => -φ p) ∩ E₁ = E₁ := by
          ext p
          simp only [Set.mem_inter_iff, Function.mem_support, hE₁, Set.mem_setOf_eq]
          constructor
          · exact fun h => h.2
          · exact fun h => ⟨by linarith, h⟩
        rw [this]; exact hνE₁
      · filter_upwards [ae_restrict_mem hE₁m] with p hp
        simp only [Pi.zero_apply]
        have : φ p < 0 := hp
        linarith
    rw [integral_neg] at hpos
    linarith
  · rw [setIntegral_congr_ae hE₂m (hφe.mono fun p hp _ => hp)]
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hφI.integrableOn]
    · have : Function.support φ ∩ E₂ = E₂ := by
        ext p
        simp only [Set.mem_inter_iff, Function.mem_support, hE₂, Set.mem_setOf_eq]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨h.ne', h⟩
      rw [this]; exact hνE₂
    · filter_upwards [ae_restrict_mem hE₂m] with p hp
      exact (show (0 : ℝ) < φ p from hp).le

omit [MeasurableSpace (Y₁ × Y₂)] in
-- (Internal helper, not a book item.)
lemma aux_r4_indicator_given {G : Set (ℝ × Y₁)} {E : Set (ℝ × (Y₁ × Y₂))} {p : ℝ × (Y₁ × Y₂)}
    (hp : p ∈ E ↔ (p.1, p.2.1) ∈ G) (φ : ℝ × Y₁ → ℝ) :
    G.indicator φ (p.1, p.2.1) = E.indicator (fun q => φ (q.1, q.2.1)) p := by
  by_cases h : (p.1, p.2.1) ∈ G
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hp.2 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hp.1 h'))]

-- (Internal helper, not a book item.)
lemma aux_r4_not_secondBest_of_given_direction {s : ℝ → Y₁ → ℝ} {a : ℝ} {D : Set ℝ}
    (H : AuxR4Setup M (payoffAndFirst s) a D) (hsb : M.IsSecondBestGiven s a)
    (hsep : M.AgentChoiceWellSeparatedGiven s a) (hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    {η₀ : ℝ × Y₁ → ℝ} {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable (fun p : ℝ × (Y₁ × Y₂) => η₀ (p.1, p.2.1)) M.ν)
    (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η₀ (p.1, p.2.1)| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR4Good M (payoffAndFirst s) a D n → η₀ (p.1, p.2.1) = 0)
    (h1 : 0 < ∫ p, η₀ (p.1, p.2.1) * M.f p.1 p.2 a ∂M.ν)
    (h2 : ∫ p, η₀ (p.1, p.2.1) * M.fa p.1 p.2 a ∂M.ν = 0)
    (h3 : ∫ p, auxR4Mrs M (payoffAndFirst s) p * η₀ (p.1, p.2.1) * M.f p.1 p.2 a ∂M.ν < 0) :
    False := by
  obtain ⟨t, -, hcls, hint, hmax, hP, hW⟩ := H.dominates_of_caseA_witness hsep hquad
    (η := fun p => η₀ (p.1, p.2.1)) hηm hC0 hC hn h1 h2 h3
  have e : auxR4Pert M (payoffAndFirst s) (fun p => η₀ (p.1, p.2.1)) t =
      payoffAndFirst (fun x y₁ => auxGenUinv M (M.U (s x y₁) + t * η₀ (x, y₁))) := rfl
  rw [e] at hcls hint hmax hP hW
  have hfeas : M.IsFeasible
      (payoffAndFirst (fun x y₁ => auxGenUinv M (M.U (s x y₁) + t * η₀ (x, y₁)))) a :=
    ⟨hcls, hint, hsb.1.2.2.1.trans hW.le, hmax⟩
  have := hsb.2 _ a hfeas
  linarith

-- (Internal helper, not a book item.)
lemma aux_r4_mrs_gain_integrable_of_setup {s : ℝ → Y₁ → ℝ} {a : ℝ} {D : Set ℝ}
    (H : AuxR4Setup M (payoffAndFirst s) a D) (hsb : M.IsSecondBestGiven s a)
    (hsep : M.AgentChoiceWellSeparatedGiven s a) (hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (hreg : M.DiffUnderIntegralAtGiven s a) (hG : M.PrincipalMarginalUtilityPos)
    (hni : IsNoninformativeGiven M.A M.ν M.f)
    {E₁ E₂ : Set (ℝ × (Y₁ × Y₂))} {S₁ S₂ : Set (ℝ × Y₁)} (hmI : MeasurableSet E₁)
    (hmO : MeasurableSet E₂) (hES : ∀ᵐ p ∂M.ν, (p ∈ E₁ ↔ (p.1, p.2.1) ∈ S₁) ∧
      (p ∈ E₂ ↔ (p.1, p.2.1) ∈ S₂))
    (hlow : ∫ p in E₁, M.fa p.1 p.2 a ∂M.ν < 0) (hhigh : 0 < ∫ p in E₂, M.fa p.1 p.2 a ∂M.ν) :
    Integrable (fun p : ℝ × (Y₁ × Y₂) =>
      auxR4Mrs M (payoffAndFirst s) p * (M.U (s p.1 p.2.1) - M.U M.c) * M.f p.1 p.2 a) M.ν := by
  by_contra hnot
  have hM := H.std
  have ha := H.haA
  obtain ⟨hw0, hwm, hwint⟩ := H.mrs_gain_side hG
  replace hwint : ∀ n, IntegrableOn (fun p : ℝ × (Y₁ × Y₂) =>
      auxR4Mrs M (payoffAndFirst s) p * (M.U (s p.1 p.2.1) - M.U M.c) * M.f p.1 p.2 a)
      (auxR4Good M (payoffAndFirst s) a D n) M.ν := hwint
  obtain ⟨Good', hG'⟩ := aux_r4_good_given H hni
  have hg₁i : Integrable (E₁.indicator
    (fun p => M.fa p.1 p.2 a)) M.ν := H.faInt.indicator hmI
  have hg₂i : Integrable (E₂.indicator
    (fun p => M.fa p.1 p.2 a)) M.ν := H.faInt.indicator hmO
  have hg₁int : ∫ p, E₁.indicator
      (fun p => M.fa p.1 p.2 a) p ∂M.ν < 0 := by
    rw [integral_indicator hmI]; exact hlow
  have hg₂int : 0 < ∫ p, E₂.indicator
      (fun p => M.fa p.1 p.2 a) p ∂M.ν := by
    rw [integral_indicator hmO]; exact hhigh
  obtain ⟨n₁, hn₁⟩ := aux_gen_setIntegral_eventually_neg hg₁i H.good_mono H.good_null
    H.good_cover hg₁int
  obtain ⟨n₂, hn₂⟩ := aux_gen_setIntegral_eventually_pos hg₂i H.good_mono H.good_null
    H.good_cover hg₂int
  -- the two test sets, at the stage `n₀`
  set n₀ := max n₁ n₂ with hn₀
  set B₁ : Set (ℝ × (Y₁ × Y₂)) := auxR4Good M (payoffAndFirst s) a D n₀ ∩ E₁ with hB₁
  set B₂ : Set (ℝ × (Y₁ × Y₂)) := auxR4Good M (payoffAndFirst s) a D n₀ ∩ E₂ with hB₂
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
  have hΔfi : Integrable (fun p : ℝ × (Y₁ × Y₂) => (M.U (s p.1 p.2.1) - M.U M.c) * M.f p.1 p.2 a)
      M.ν := by
    have := (H.cls.2 a ha).sub ((hM.density a ha).1.const_mul (M.U M.c))
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, payoffAndFirst]; ring
  have hΔfai : Integrable (fun p : ℝ × (Y₁ × Y₂) => (M.U (s p.1 p.2.1) - M.U M.c) * M.fa p.1 p.2 a)
      M.ν := by
    have := hreg.2.1.sub (H.faInt.const_mul (M.U M.c))
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply]; ring
  set I₁ := ∫ p, ‖(M.U (s p.1 p.2.1) - M.U M.c) * M.f p.1 p.2 a‖ ∂M.ν with hI₁
  set I₂ := ∫ p, ‖(M.U (s p.1 p.2.1) - M.U M.c) * M.fa p.1 p.2 a‖ ∂M.ν with hI₂
  set R₁ : ℕ → ℝ := fun N => 1 + ∫ p in auxR4Good M (payoffAndFirst s) a D N,
    (M.U (s p.1 p.2.1) - M.U M.c) * M.f p.1 p.2 a ∂M.ν with hR₁
  set R₂ : ℕ → ℝ := fun N => ∫ p in auxR4Good M (payoffAndFirst s) a D N,
    (M.U (s p.1 p.2.1) - M.U M.c) * M.fa p.1 p.2 a ∂M.ν with hR₂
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
  set c₁ := ∫ p in B₁, auxR4Mrs M (payoffAndFirst s) p * M.f p.1 p.2 a ∂M.ν with hc₁
  set c₂ := ∫ p in B₂, auxR4Mrs M (payoffAndFirst s) p * M.f p.1 p.2 a ∂M.ν with hc₂
  -- the stage `N` at which the heavy integral dominates
  obtain ⟨N, hN⟩ := H.mrs_gain_unbounded hG hnot (Bβ * |c₁| + Bγ * |c₂|)
  replace hN : Bβ * |c₁| + Bγ * |c₂| < ∫ p in auxR4Good M (payoffAndFirst s) a D N,
      auxR4Mrs M (payoffAndFirst s) p * (M.U (s p.1 p.2.1) - M.U M.c) * M.f p.1 p.2 a ∂M.ν := hN
  set n' := max N n₀ with hn'
  -- the direction on payoff-signal pairs and its payoff-only version
  set ηE : ℝ × (Y₁ × Y₂) → ℝ := fun p => (auxR4Good M (payoffAndFirst s) a D N).indicator
    (fun q => M.U M.c - M.U (s q.1 q.2.1)) p + B₁.indicator (fun _ => β N) p +
    B₂.indicator (fun _ => γ N) p with hηE
  set η₀ : ℝ × Y₁ → ℝ := fun x => (Good' N).indicator (fun x => M.U M.c - M.U (s x.1 x.2)) x +
    (Good' n₀ ∩ S₁).indicator (fun _ => β N) x +
    (Good' n₀ ∩ S₂).indicator (fun _ => γ N) x with hη₀
  have hηeq : ∀ᵐ p ∂M.ν, η₀ (p.1, p.2.1) = ηE p := by
    filter_upwards [hG', hES] with p hp hpE
    have h1 : p ∈ B₁ ↔ (p.1, p.2.1) ∈ Good' n₀ ∩ S₁ :=
      ⟨fun h => ⟨(hp n₀).1 h.1, hpE.1.1 h.2⟩, fun h => ⟨(hp n₀).2 h.1, hpE.1.2 h.2⟩⟩
    have h2 : p ∈ B₂ ↔ (p.1, p.2.1) ∈ Good' n₀ ∩ S₂ :=
      ⟨fun h => ⟨(hp n₀).1 h.1, hpE.2.1 h.2⟩, fun h => ⟨(hp n₀).2 h.1, hpE.2.2 h.2⟩⟩
    simp only [hη₀, hηE]
    rw [aux_r4_indicator_given (hp N) (fun x => M.U M.c - M.U (s x.1 x.2)),
      aux_r4_indicator_given h1 (fun _ => β N), aux_r4_indicator_given h2 (fun _ => γ N)]
  have hηEeq : ηE =ᵐ[M.ν] fun p => η₀ (p.1, p.2.1) := hηeq.mono fun p hp => hp.symm
  -- measurability
  have hφm : AEStronglyMeasurable (fun q : ℝ × (Y₁ × Y₂) => M.U M.c - M.U (s q.1 q.2.1)) M.ν :=
    aestronglyMeasurable_const.sub
      ((aux_continuous_U hM).comp_aestronglyMeasurable H.hsm.aestronglyMeasurable)
  have hηEm : AEStronglyMeasurable ηE M.ν :=
    ((hφm.indicator₀ (H.good_null N)).add (aestronglyMeasurable_const.indicator₀ hB₁n)).add
      (aestronglyMeasurable_const.indicator₀ hB₂n)
  have hηm : AEStronglyMeasurable (fun p : ℝ × (Y₁ × Y₂) => η₀ (p.1, p.2.1)) M.ν := hηEm.congr hηEeq
  -- the bound
  obtain ⟨Cu, hCu⟩ := (isCompact_Icc (a := M.c)
    (b := M.d + ((N : ℝ) + 1))).exists_bound_of_continuousOn (aux_continuous_U hM).continuousOn
  set C : ℝ := |M.U M.c| + |Cu| + |β N| + |γ N| with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hC : ∀ᵐ p ∂M.ν, |η₀ (p.1, p.2.1)| ≤ C := by
    filter_upwards [hηeq, H.cls.1] with p hp hpI
    rw [hp]
    have hpI' : s p.1 p.2.1 ∈ Icc M.c (M.d + p.1) := hpI
    have e1 : |(auxR4Good M (payoffAndFirst s) a D N).indicator (fun q => M.U M.c - M.U (s q.1
        q.2.1)) p| ≤
        |M.U M.c| + |Cu| := by
      by_cases hpE : p ∈ auxR4Good M (payoffAndFirst s) a D N
      · rw [Set.indicator_of_mem hpE]
        have hx : p.1 ≤ (N : ℝ) + 1 := (abs_le.1 hpE.1).2
        have hUs : ‖M.U (s p.1 p.2.1)‖ ≤ Cu := hCu _ ⟨hpI'.1, by linarith [hpI'.2]⟩
        rw [Real.norm_eq_abs] at hUs
        calc |M.U M.c - M.U (s p.1 p.2.1)| ≤ |M.U M.c| + |M.U (s p.1 p.2.1)| := abs_sub _ _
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
    calc |ηE p| ≤ |(auxR4Good M (payoffAndFirst s) a D N).indicator (fun q => M.U M.c - M.U (s q.1
        q.2.1)) p| +
          |B₁.indicator (fun _ => β N) p| + |B₂.indicator (fun _ => γ N) p| := aux_gen_abs_add3
      _ ≤ C := by simp only [hCdef]; linarith
  -- vanishing off the good set at stage `n'`
  have hn : ∀ᵐ p ∂M.ν, p ∉ auxR4Good M (payoffAndFirst s) a D n' → η₀ (p.1, p.2.1) = 0 := by
    filter_upwards [hηeq] with p hp hpn
    rw [hp]
    have hN' : p ∉ auxR4Good M (payoffAndFirst s) a D N := fun h => hpn (H.good_mono (le_max_left _
        _) h)
    have hn₀' : p ∉ auxR4Good M (payoffAndFirst s) a D n₀ := fun h => hpn (H.good_mono
        (le_max_right _ _) h)
    have hB₁' : p ∉ B₁ := fun h => hn₀' h.1
    have hB₂' : p ∉ B₂ := fun h => hn₀' h.1
    simp only [hηE]
    rw [Set.indicator_of_notMem hN', Set.indicator_of_notMem hB₁', Set.indicator_of_notMem hB₂']
    ring
  -- the three functionals
  have hnegΔf : Integrable (fun p : ℝ × (Y₁ × Y₂) => (M.U M.c - M.U (s p.1 p.2.1)) * M.f p.1 p.2 a)
      M.ν := by
    refine hΔfi.neg.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.neg_apply]; ring
  have hnegΔfa : Integrable (fun p : ℝ × (Y₁ × Y₂) => (M.U M.c - M.U (s p.1 p.2.1)) * M.fa p.1 p.2
      a) M.ν := by
    refine hΔfai.neg.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.neg_apply]; ring
  have hnegw : IntegrableOn (fun p : ℝ × (Y₁ × Y₂) => (M.U M.c - M.U (s p.1 p.2.1)) *
      (auxR4Mrs M (payoffAndFirst s) p * M.f p.1 p.2 a)) (auxR4Good M (payoffAndFirst s) a D N) M.ν
          := by
    refine (hwint N).neg.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.neg_apply]; ring
  have hmfB₁ : IntegrableOn (fun p : ℝ × (Y₁ × Y₂) => auxR4Mrs M (payoffAndFirst s) p * M.f p.1 p.2
      a) B₁ M.ν :=
    (H.integrableOn_mf n₀).mono_set Set.inter_subset_left
  have hmfB₂ : IntegrableOn (fun p : ℝ × (Y₁ × Y₂) => auxR4Mrs M (payoffAndFirst s) p * M.f p.1 p.2
      a) B₂ M.ν :=
    (H.integrableOn_mf n₀).mono_set Set.inter_subset_left
  have hfB₁ : IntegrableOn (fun p : ℝ × (Y₁ × Y₂) => M.f p.1 p.2 a) B₁ M.ν :=
    (hM.density a ha).1.integrableOn
  have hfB₂ : IntegrableOn (fun p : ℝ × (Y₁ × Y₂) => M.f p.1 p.2 a) B₂ M.ν :=
    (hM.density a ha).1.integrableOn
  have hfaB₁ : IntegrableOn (fun p : ℝ × (Y₁ × Y₂) => M.fa p.1 p.2 a) B₁ M.ν := H.faInt.integrableOn
  have hfaB₂ : IntegrableOn (fun p : ℝ × (Y₁ × Y₂) => M.fa p.1 p.2 a) B₂ M.ν := H.faInt.integrableOn
  have hneg1 : ∫ p in auxR4Good M (payoffAndFirst s) a D N, (M.U M.c - M.U (s p.1 p.2.1)) * M.f p.1
      p.2 a ∂M.ν =
      -∫ p in auxR4Good M (payoffAndFirst s) a D N, (M.U (s p.1 p.2.1) - M.U M.c) * M.f p.1 p.2 a
          ∂M.ν := by
    rw [← integral_neg]; congr 1; funext p; ring
  have hneg2 : ∫ p in auxR4Good M (payoffAndFirst s) a D N, (M.U M.c - M.U (s p.1 p.2.1)) * M.fa
      p.1 p.2 a ∂M.ν =
      -∫ p in auxR4Good M (payoffAndFirst s) a D N, (M.U (s p.1 p.2.1) - M.U M.c) * M.fa p.1 p.2 a
          ∂M.ν := by
    rw [← integral_neg]; congr 1; funext p; ring
  have hneg3 : ∫ p in auxR4Good M (payoffAndFirst s) a D N, (M.U M.c - M.U (s p.1 p.2.1)) *
      (auxR4Mrs M (payoffAndFirst s) p * M.f p.1 p.2 a) ∂M.ν =
      -∫ p in auxR4Good M (payoffAndFirst s) a D N,
        auxR4Mrs M (payoffAndFirst s) p * (M.U (s p.1 p.2.1) - M.U M.c) * M.f p.1 p.2 a ∂M.ν := by
    rw [← integral_neg]; congr 1; funext p; ring
  have h1 : 0 < ∫ p, η₀ (p.1, p.2.1) * M.f p.1 p.2 a ∂M.ν := by
    have e := (aux_gen_three_indicator_integral (H.good_null N) hB₁n hB₂n
      (φ := fun q => M.U M.c - M.U (s q.1 q.2.1)) (F := fun p => M.f p.1 p.2 a) (β := β N) (γ := γ
          N)
      hnegΔf.integrableOn hfB₁ hfB₂).2
    have hre : (fun p : ℝ × (Y₁ × Y₂) => η₀ (p.1, p.2.1) * M.f p.1 p.2 a) =ᵐ[M.ν]
        fun p => ηE p * M.f p.1 p.2 a := by
      filter_upwards [hηeq] with p hp
      rw [hp]
    rw [integral_congr_ae hre]
    simp only [hηE] at e ⊢
    rw [e, hneg1]
    have := (hβγ N).1
    simp only [hR₁] at this
    linarith
  have h2 : ∫ p, η₀ (p.1, p.2.1) * M.fa p.1 p.2 a ∂M.ν = 0 := by
    have e := (aux_gen_three_indicator_integral (H.good_null N) hB₁n hB₂n
      (φ := fun q => M.U M.c - M.U (s q.1 q.2.1)) (F := fun p => M.fa p.1 p.2 a) (β := β N) (γ := γ
          N)
      hnegΔfa.integrableOn hfaB₁ hfaB₂).2
    have hre : (fun p : ℝ × (Y₁ × Y₂) => η₀ (p.1, p.2.1) * M.fa p.1 p.2 a) =ᵐ[M.ν]
        fun p => ηE p * M.fa p.1 p.2 a := by
      filter_upwards [hηeq] with p hp
      rw [hp]
    rw [integral_congr_ae hre]
    simp only [hηE] at e ⊢
    rw [e, hneg2]
    have := (hβγ N).2
    simp only [hR₂] at this
    linarith
  have h3 : ∫ p, auxR4Mrs M (payoffAndFirst s) p * η₀ (p.1, p.2.1) * M.f p.1 p.2 a ∂M.ν < 0 := by
    have e := (aux_gen_three_indicator_integral (H.good_null N) hB₁n hB₂n
      (φ := fun q => M.U M.c - M.U (s q.1 q.2.1)) (F := fun p => auxR4Mrs M (payoffAndFirst s) p *
          M.f p.1 p.2 a)
      (β := β N) (γ := γ N) hnegw hmfB₁ hmfB₂).2
    have hre : (fun p : ℝ × (Y₁ × Y₂) => auxR4Mrs M (payoffAndFirst s) p * η₀ (p.1, p.2.1) * M.f
        p.1 p.2 a) =ᵐ[M.ν]
        fun p => ηE p * (auxR4Mrs M (payoffAndFirst s) p * M.f p.1 p.2 a) := by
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
  exact aux_r4_not_secondBest_of_given_direction H hsb hsep hquad (n := n') hηm hC0 hC hn h1 h2 h3


-- (Internal helper, not a book item.)
lemma aux_r4_mrs_gain_integrable (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    {s : ℝ → Y₁ → ℝ} {a : ℝ} (hsb : M.IsSecondBestGiven s a) (hinterior : a ∈ interior M.A)
    (hband : M.StrictlyInsideBandGiven s) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) (hsep : M.AgentChoiceWellSeparatedGiven s a)
    (hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBoundGiven s a) (hreg : M.DiffUnderIntegralAtGiven s a)
    (hni : IsNoninformativeGiven M.A M.ν M.f) :
    Integrable (fun p : ℝ × (Y₁ × Y₂) => deriv M.G (p.1 - s p.1 p.2.1) /
      deriv M.U (s p.1 p.2.1) * (M.U (s p.1 p.2.1) - M.U M.c) * M.f p.1 p.2 a) M.ν := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR4Setup M (payoffAndFirst s) a D :=
    ⟨hM, hsb.1.1, hsb.1.2.1, hband, hU, hinterior, hreg.1, hDA, hAD, hDc⟩
  obtain ⟨E₁, E₂, S₁, S₂, hmI, hmO, hES, hlow, hhigh⟩ :=
    aux_r4_fa_sign_sets hM hV hsb hinterior hquad hquadlb hreg hni
  exact aux_r4_mrs_gain_integrable_of_setup H hsb hsep hquad hreg hG hni hmI hmO hES hlow hhigh

-- (Internal helper, not a book item.)
lemma aux_r4_G_c_integrable_at_secondBest (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (hU : M.AgentMarginalUtilityNonneg) {s : ℝ → Y₁ → ℝ} {a : ℝ} (hsb : M.IsSecondBestGiven s a)
    (hband : M.StrictlyInsideBandGiven s)
    (hmU : Integrable (fun p : ℝ × (Y₁ × Y₂) => deriv M.G (p.1 - s p.1 p.2.1) / deriv M.U (s p.1
        p.2.1) *
      (M.U (s p.1 p.2.1) - M.U M.c) * M.f p.1 p.2 a) M.ν) :
    Integrable (fun p : ℝ × (Y₁ × Y₂) => M.G (p.1 - M.c) * M.f p.1 p.2 a) M.ν := by
  have ha : a ∈ M.A := hsb.1.2.2.2.1
  have hm : AEStronglyMeasurable (fun p : ℝ × (Y₁ × Y₂) => M.G (p.1 - M.c) * M.f p.1 p.2 a) M.ν :=
    ((aux_continuous_G hM).comp_aestronglyMeasurable
      ((measurable_fst.sub_const M.c).aestronglyMeasurable)).mul
      (hM.density a ha).1.aestronglyMeasurable
  have hup : Integrable (fun p : ℝ × (Y₁ × Y₂) => (M.G (p.1 - s p.1 p.2.1) +
      deriv M.G (p.1 - s p.1 p.2.1) / deriv M.U (s p.1 p.2.1) * (M.U (s p.1 p.2.1) - M.U M.c)) *
        M.f p.1 p.2 a) M.ν := by
    refine (hsb.1.2.1.add hmU).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, payoffAndFirst]; ring
  have hpt : ∀ᵐ p ∂M.ν, M.G (-M.d) ≤ M.G (p.1 - M.c) ∧ M.G (p.1 - M.c) ≤
      M.G (p.1 - s p.1 p.2.1) + deriv M.G (p.1 - s p.1 p.2.1) / deriv M.U (s p.1 p.2.1) *
        (M.U (s p.1 p.2.1) - M.U M.c) := by
    filter_upwards [hsb.1.1.1, hband, hG, hU] with p hp hb hGp hUp
    have hp' : s p.1 p.2.1 ∈ Icc M.c (M.d + p.1) := hp
    have hGm := aux_strictMonoOn_G hM (lo := -M.d) (hi := p.1 - M.c) (fun z hz => by
      have := hGp (p.1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simpa using this)
    have h1 : M.G (-M.d) ≤ M.G (p.1 - M.c) :=
      hGm.monotoneOn ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
    have hU'pos : 0 < deriv M.U (s p.1 p.2.1) := aux_deriv_U_pos hM hUp ⟨hp'.1, hb.2⟩
    have hG'pos : 0 < deriv M.G (p.1 - s p.1 p.2.1) := hGp (s p.1 p.2.1) hp'
    have htG := aux_gen_tangent_le (aux_concaveOn_G hM) hM.principal_concave.1
      (p.1 - s p.1 p.2.1) (p.1 - M.c)
    have htU := aux_gen_tangent_le (aux_concaveOn_U hM) hM.agent_riskAverse.1 (s p.1 p.2.1) M.c
    have hsc : s p.1 p.2.1 - M.c ≤ (M.U (s p.1 p.2.1) - M.U M.c) / deriv M.U (s p.1 p.2.1) := by
      rw [le_div_iff₀ hU'pos]; nlinarith
    have h2 : deriv M.G (p.1 - s p.1 p.2.1) * (s p.1 p.2.1 - M.c) ≤
        deriv M.G (p.1 - s p.1 p.2.1) / deriv M.U (s p.1 p.2.1) * (M.U (s p.1 p.2.1) - M.U M.c) :=
            by
      calc deriv M.G (p.1 - s p.1 p.2.1) * (s p.1 p.2.1 - M.c)
          ≤ deriv M.G (p.1 - s p.1 p.2.1) * ((M.U (s p.1 p.2.1) - M.U M.c) / deriv M.U (s p.1
              p.2.1)) :=
            mul_le_mul_of_nonneg_left hsc hG'pos.le
        _ = _ := by ring
    have e : p.1 - M.c - (p.1 - s p.1 p.2.1) = s p.1 p.2.1 - M.c := by ring
    rw [e] at htG
    exact ⟨h1, by linarith⟩
  refine integrable_of_le_of_le hm ?_ ?_ ((hM.density a ha).1.const_mul (M.G (-M.d))) hup
  · filter_upwards [hpt, hM.support a ha] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp.1 hfp.le
  · filter_upwards [hpt, hM.support a ha] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp.2 hfp.le


-- (Internal helper, not a book item.)
theorem aux_r4_false_of_confined_heavy_implementation (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {s : ℝ → Y₁ → ℝ} {a : ℝ} (hsb : M.IsSecondBestGiven s a)
    (hlight : Integrable (fun p : ℝ × (Y₁ × Y₂) => M.G (p.1 - M.c) * M.f p.1 p.2 a) M.ν)
    (h7 : ((∀ b ∈ M.A,
          Integrable (fun p : ℝ × (Y₁ × Y₂) => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
        ∃ t' : ℝ → Y₁ → ℝ, ∃ a'' : ℝ, M.InClass (payoffAndFirst t') ∧
          Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffAndFirst t')) M.A a'' ∧
          M.Hbar ≤ M.agentEU (payoffAndFirst t') a'' ∧
          ¬ Integrable (fun p : ℝ × (Y₁ × Y₂) => M.G (p.1 - t' p.1 p.2.1) * M.f p.1 p.2 a'') M.ν ∧
          ∃ v ∈ M.A, a'' ≤ v ∧
            ((∀ b ∈ M.A, v < b →
              (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) + M.U M.c - M.V b <
                M.agentEU (payoffAndFirst t') a'') ∨
            ∃ K₀ δ : ℝ, 0 < δ ∧ ∀ b ∈ M.A, v < b → M.agentEU (payoffAndFirst t') b +
              ∫ p in Prod.fst ⁻¹' Ioi K₀, (M.U (M.d + p.1) - M.U (t' p.1 p.2.1)) * M.f p.1 p.2 b
                  ∂M.ν ≤
                M.agentEU (payoffAndFirst t') a'' - δ))) :
    False := by
  obtain ⟨hg, t', a'', ht', hmax'', hIR'', hheavy, v, hv, hav, h⟩ := h7
  have ha'' : a'' ∈ M.A := hmax''.1
  have hcd : ∀ᵐ p ∂M.ν, M.c ≤ M.d + p.1 :=
    (ht'.1 : ∀ᵐ p ∂M.ν, payoffAndFirst t' p.1 p.2 ∈ Icc M.c (M.d + p.1)).mono
      fun p hp => hp.1.trans hp.2
  have hheavyc : ¬ Integrable (fun p : ℝ × (Y₁ × Y₂) => M.G (p.1 - M.c) * M.f p.1 p.2 a'') M.ν :=
    fun h => hheavy (aux_r4_G_rule_integrable_of_top hM hU hG ht' ha'' h)
  have hlt : a < a'' :=
    aux_gen_secondBest_lt_of_heavy hM hFa hA hG hcd hsb.1.2.2.2.1 ha'' hlight hheavyc
  rcases h with hcoer | ⟨K₀, δ, hδ, hgap⟩
  · exact hheavy (aux_r4g_principal_integrable_confined hM hV hFa hA hG hU ht' (aux_r4_steer_cmp
      hsb t')
      hmax'' hIR'' hsb.1.2.2.2.1 hlt hlight hg hv hav hcoer)
  · exact hheavy (aux_r4g_principal_integrable_gap hM hV hFa hA hG hU ht' (aux_r4_steer_cmp hsb t')
      hmax'' hIR'' hsb.1.2.2.2.1 hlt hlight hg hv hav hδ hgap)

-- (Internal helper, not a book item.)
theorem aux_r4_false_of_deterred_heavy_implementation (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hA : IsPreconnected M.A)
    (hG : M.PrincipalMarginalUtilityPos) (hU : M.AgentMarginalUtilityNonneg)
    {s : ℝ → Y₁ → ℝ} {a : ℝ} (hsb : M.IsSecondBestGiven s a)
    (hlight : Integrable (fun p : ℝ × (Y₁ × Y₂) => M.G (p.1 - M.c) * M.f p.1 p.2 a) M.ν)
    (h7 : ((∀ b ∈ M.A,
          Integrable (fun p : ℝ × (Y₁ × Y₂) => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
        ∃ t' : ℝ → Y₁ → ℝ, ∃ a'' : ℝ, M.InClass (payoffAndFirst t') ∧
          Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffAndFirst t')) M.A a'' ∧
          M.Hbar ≤ M.agentEU (payoffAndFirst t') a'' ∧
          ¬ Integrable (fun p : ℝ × (Y₁ × Y₂) => M.G (p.1 - t' p.1 p.2.1) * M.f p.1 p.2 a'') M.ν ∧
          ∃ v ∈ M.A, a'' ≤ v ∧
            ∀ L : ℕ, ∃ εmax > (0 : ℝ), ∃ Kmin : ℝ, ∀ ε' K' : ℝ, 0 < ε' → ε' ≤ εmax →
              Kmin ≤ K' → ∀ b ∈ M.A, v < b →
                M.agentEU (auxR4Steer M (payoffAndFirst t') ε' K' L) b <
                  M.agentEU (auxR4Steer M (payoffAndFirst t') ε' K' L) a'')) :
    False := by
  obtain ⟨hg, t', a'', ht', hmax'', hIR'', hheavy, v, hv, hav, hhi⟩ := h7
  have ha'' : a'' ∈ M.A := hmax''.1
  have hcd : ∀ᵐ p ∂M.ν, M.c ≤ M.d + p.1 :=
    (ht'.1 : ∀ᵐ p ∂M.ν, payoffAndFirst t' p.1 p.2 ∈ Icc M.c (M.d + p.1)).mono
      fun p hp => hp.1.trans hp.2
  have hheavyc : ¬ Integrable (fun p : ℝ × (Y₁ × Y₂) => M.G (p.1 - M.c) * M.f p.1 p.2 a'') M.ν :=
    fun h => hheavy (aux_r4_G_rule_integrable_of_top hM hU hG ht' ha'' h)
  have hlt : a < a'' :=
    aux_gen_secondBest_lt_of_heavy hM hFa hA hG hcd hsb.1.2.2.2.1 ha'' hlight hheavyc
  obtain ⟨L, hL⟩ := aux_r4g_truncation_level_of_heavy hM hG hU ht' ha'' hheavy
    (max (M.principalEU (payoffAndFirst s) a - M.G (-M.d) + 1)
      ((∫ p, (M.G (p.1 - M.c) - M.G (-M.d)) * M.f p.1 p.2 a ∂M.ν) + 3))
  obtain ⟨εmax, hεmax, Kmin, hhigh⟩ := hhi L
  exact aux_r4g_principal_integrable_core hM hV hFa hA hG hU ht' (aux_r4_steer_cmp hsb t') hmax''
      hIR''
    hsb.1.2.2.2.1 hlt hlight hg hv hav (lt_of_le_of_lt (le_max_left _ _) hL)
    (lt_of_le_of_lt (le_max_right _ _) hL) hεmax hhigh

def aux_r4_ce_integrable_residual_unconfined_asProp : Prop :=
  ∀ {Y₁ Y₂ : Type} [MeasurableSpace (Y₁ × Y₂)] {M : SignalModel (Y₁ × Y₂)}
    (s : ℝ → Y₁ → ℝ) (a : ℝ)
    (_hsb : M.IsSecondBestGiven s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffAndFirst s)) M.A b → b = a)
    (_hinterior : a ∈ interior M.A)
    (_hriskAverse : Differentiable ℝ M.U ∧ Differentiable ℝ (deriv M.U) ∧
      ∀ w, deriv (deriv M.U) w < 0)
    (_hprincipalConcave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
      ∀ w, deriv (deriv M.G) w ≤ 0)
    (_hV : M.MarginalDisutilityPos) (_hFa : M.FaNonpos)
    (_hdensity : ∀ b ∈ M.A, Integrable (fun p => M.f p.1 p.2 b) M.ν ∧ ∫ p, M.f p.1 p.2 b ∂M.ν = 1)
    (_hderivs : ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ ∀ x y,
      HasDerivWithinAt (fun b' => M.f x y b') (M.fa x y b) M.A b ∧
      HasDerivWithinAt (fun b' => M.fa x y b') (M.faa x y b) M.A b)
    (_h21g : M.InFootnote21ClassGiven) (_hband : M.StrictlyInsideBandGiven s)
    (_hG : M.PrincipalMarginalUtilityPos) (_hA : IsPreconnected M.A)
    (_hU : M.AgentMarginalUtilityNonneg) (_hsep : M.AgentChoiceWellSeparatedGiven s a)
    (_hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (_hquadlb : M.AgentChoiceQuadraticLowerBoundGiven s a) (_hreg : M.DiffUnderIntegralAtGiven s a)
    (_hzf : M.ZeroFreeAlongActions)
    (_hni : IsNoninformativeGiven M.A M.ν M.f)
    {σ : ℝ → Y₁ × Y₂ → ℝ} {a' : ℝ} (_hdom : M.StrictlyParetoDominatesGiven σ a' s a)
    {𝒢 : MeasurableSpace (ℝ × (Y₁ × Y₂))} (_h𝒢 : 𝒢 ≤ Prod.instMeasurableSpace)
    (_hfst : Measurable[𝒢] (Prod.fst : ℝ × (Y₁ × Y₂) → ℝ))
    (_hρ : ∀ b ∈ M.A, AEStronglyMeasurable[𝒢] (fun p => M.f p.1 p.2 b / M.f p.1 p.2 a') M.ν)
    {t : ℝ → Y₁ → ℝ} (_ht : M.InClass (payoffAndFirst t))
    (_htW : ∀ b ∈ M.A, M.agentEU (payoffAndFirst t) b = M.agentEU σ b)
    (_htF : ∀ᵐ p ∂M.ν, M.U (t p.1 p.2.1) = (auxGenLaw M a')[fun q => M.U (σ q.1 q.2) | 𝒢] p ∧
      t p.1 p.2.1 ∈ Icc M.c (M.d + p.1))
    {L : ℝ × (Y₁ × Y₂) → ℝ} (_hL : Integrable (fun p => L p * M.f p.1 p.2 a') M.ν)
    (_hLt : ∀ᵐ p ∂M.ν, L p ≤ M.G (p.1 - t p.1 p.2.1))
    (_hLσ : ∫ p, L p * M.f p.1 p.2 a' ∂M.ν = M.principalEU σ a')
    (_htop : ¬ Integrable (fun p : ℝ × (Y₁ × Y₂) => M.G (p.1 - M.c) * M.f p.1 p.2 a') M.ν)
    (_hmU : Integrable (fun p : ℝ × (Y₁ × Y₂) => deriv M.G (p.1 - s p.1 p.2.1) / deriv M.U (s p.1
        p.2.1) *
      (M.U (s p.1 p.2.1) - M.U M.c) * M.f p.1 p.2 a) M.ν)
    (_hsub : ∀ u₀ > 0, ∃ w, M.c ≤ w ∧ deriv M.U w < u₀)
    (_hlight : Integrable (fun p : ℝ × (Y₁ × Y₂) => M.G (p.1 - M.c) * M.f p.1 p.2 a) M.ν)
    (_hlt : a < a')
    (_hcase : ¬ ((∃ Ub, (∀ w, M.c ≤ w → M.U w ≤ Ub) ∧
        IsCompact (M.A ∩ {b | M.V b ≤ Ub - M.agentEU (payoffAndFirst t) a'})) ∨
      (IsCompact M.A ∧
        Integrable (fun p : ℝ × (Y₁ × Y₂) => M.U (M.d + p.1) * M.f p.1 p.2 (sSup M.A)) M.ν)))
    (_hcase5 : ¬ ((∀ b ∈ M.A,
        Integrable (fun p : ℝ × (Y₁ × Y₂) => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
      ∃ v ∈ M.A, a' ≤ v ∧
        ((∀ b ∈ M.A, v < b →
          (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) + M.U M.c - M.V b <
            M.agentEU (payoffAndFirst t) a') ∨
        ∃ K₀ δ : ℝ, 0 < δ ∧ ∀ b ∈ M.A, v < b → M.agentEU (payoffAndFirst t) b +
          ∫ p in Prod.fst ⁻¹' Ioi K₀, (M.U (M.d + p.1) - M.U (t p.1 p.2.1)) * M.f p.1 p.2 b ∂M.ν ≤
            M.agentEU (payoffAndFirst t) a' - δ)))
    (_h7 : ¬ ((∀ b ∈ M.A,
          Integrable (fun p : ℝ × (Y₁ × Y₂) => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
        ∃ t' : ℝ → Y₁ → ℝ, ∃ a'' : ℝ, M.InClass (payoffAndFirst t') ∧
          Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffAndFirst t')) M.A a'' ∧
          M.Hbar ≤ M.agentEU (payoffAndFirst t') a'' ∧
          ¬ Integrable (fun p : ℝ × (Y₁ × Y₂) => M.G (p.1 - t' p.1 p.2.1) * M.f p.1 p.2 a'') M.ν ∧
          ∃ v ∈ M.A, a'' ≤ v ∧
            ((∀ b ∈ M.A, v < b →
              (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) + M.U M.c - M.V b <
                M.agentEU (payoffAndFirst t') a'') ∨
            ∃ K₀ δ : ℝ, 0 < δ ∧ ∀ b ∈ M.A, v < b → M.agentEU (payoffAndFirst t') b +
              ∫ p in Prod.fst ⁻¹' Ioi K₀, (M.U (M.d + p.1) - M.U (t' p.1 p.2.1)) * M.f p.1 p.2 b
                  ∂M.ν ≤
                M.agentEU (payoffAndFirst t') a'' - δ)))
    (_h7' : ¬ ((∀ b ∈ M.A,
          Integrable (fun p : ℝ × (Y₁ × Y₂) => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
        ∃ t' : ℝ → Y₁ → ℝ, ∃ a'' : ℝ, M.InClass (payoffAndFirst t') ∧
          Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffAndFirst t')) M.A a'' ∧
          M.Hbar ≤ M.agentEU (payoffAndFirst t') a'' ∧
          ¬ Integrable (fun p : ℝ × (Y₁ × Y₂) => M.G (p.1 - t' p.1 p.2.1) * M.f p.1 p.2 a'') M.ν ∧
          ∃ v ∈ M.A, a'' ≤ v ∧
            ∀ L : ℕ, ∃ εmax > (0 : ℝ), ∃ Kmin : ℝ, ∀ ε' K' : ℝ, 0 < ε' → ε' ≤ εmax →
              Kmin ≤ K' → ∀ b ∈ M.A, v < b →
                M.agentEU (auxR4Steer M (payoffAndFirst t') ε' K' L) b <
                  M.agentEU (auxR4Steer M (payoffAndFirst t') ε' K' L) a'')),
    Integrable (fun p => M.G (p.1 - t p.1 p.2.1) * M.f p.1 p.2 a') M.ν

end SignalModel
end Papers.Holmstrom1979
