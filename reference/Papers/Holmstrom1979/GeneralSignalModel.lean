/-
Holmström (1979), "Moral Hazard and Observability": *Proposition 3.*, printed p. 84; *Proof:*,
printed pp. 85–86. Full reference: `papers/README.md`.
-/
import Papers.Holmstrom1979.FiniteSignalModel
import Papers.Holmstrom1979.ReferenceMeasure

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y]

section J

variable (M : SignalModel Y)

-- (Internal helper, not a book item.)
def auxGenJ : Set ℝ := {w | M.c ≤ w ∧ 0 ≤ deriv M.U w}

-- (Internal helper, not a book item.)
noncomputable def auxGenUinv : ℝ → ℝ := Function.invFunOn M.U (auxGenJ M)

variable {M}

-- (Internal helper, not a book item.)
lemma aux_gen_mem_J {w : ℝ} : w ∈ auxGenJ M ↔ M.c ≤ w ∧ 0 ≤ deriv M.U w := Iff.rfl

-- (Internal helper, not a book item.)
lemma aux_gen_J_ordConnected (hM : M.Standing) : (auxGenJ M).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => aux_gen_mem_J.2 ⟨(aux_gen_mem_J.1 hx).1.trans hz.1,
    (aux_gen_mem_J.1 hy).2.trans ((aux_strictAnti_deriv_U hM).antitone hz.2)⟩⟩

-- (Internal helper, not a book item.)
lemma aux_gen_strictMonoOn_U_J (hM : M.Standing) : StrictMonoOn M.U (auxGenJ M) := by
  have hanti := aux_strictAnti_deriv_U hM
  refine strictMonoOn_of_deriv_pos (aux_gen_J_ordConnected hM).convex
    (aux_continuous_U hM).continuousOn ?_
  intro z hz
  obtain ⟨y, hzy, hyJ⟩ := Filter.Eventually.exists_gt
    (show ∀ᶠ x in 𝓝 z, x ∈ auxGenJ M from mem_interior_iff_mem_nhds.1 hz)
  exact lt_of_le_of_lt (aux_gen_mem_J.1 hyJ).2 (hanti hzy)

-- (Internal helper, not a book item.)
lemma aux_gen_measurableSet_image_J (hM : M.Standing) : MeasurableSet (M.U '' auxGenJ M) :=
  (((aux_gen_J_ordConnected hM).isPreconnected.image _
    (aux_continuous_U hM).continuousOn).ordConnected).measurableSet

-- (Internal helper, not a book item.)
lemma aux_gen_Uinv_spec {y : ℝ} (hy : y ∈ M.U '' auxGenJ M) :
    auxGenUinv M y ∈ auxGenJ M ∧ M.U (auxGenUinv M y) = y := by
  obtain ⟨w, hw, rfl⟩ := hy
  exact Function.invFunOn_pos ⟨w, hw, rfl⟩

-- (Internal helper, not a book item.)
lemma aux_gen_Uinv_U (hM : M.Standing) {z : ℝ} (hz : z ∈ auxGenJ M) :
    auxGenUinv M (M.U z) = z :=
  (aux_gen_strictMonoOn_U_J hM).injOn.leftInvOn_invFunOn hz

-- (Internal helper, not a book item.)
lemma aux_gen_monotoneOn_Uinv (hM : M.Standing) :
    MonotoneOn (auxGenUinv M) (M.U '' auxGenJ M) := by
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ h
  rw [aux_gen_Uinv_U hM hw₁, aux_gen_Uinv_U hM hw₂]
  exact ((aux_gen_strictMonoOn_U_J hM).le_iff_le hw₁ hw₂).1 h

-- (Internal helper, not a book item.)
lemma aux_gen_window (hM : M.Standing) {z r y : ℝ} (hr : 0 < r) (hcz : M.c + r ≤ z)
    (hUz : r ≤ deriv M.U (z + r)) (hy : |y - M.U z| ≤ r ^ 2 / 2) :
    y ∈ M.U '' auxGenJ M ∧ M.U (auxGenUinv M y) = y ∧
      auxGenUinv M y ∈ Icc (z - r / 2) (z + r / 2) ∧
      |auxGenUinv M y - z| ≤ |y - M.U z| / r := by
  have hanti := aux_strictAnti_deriv_U hM
  have hge : ∀ w, w ≤ z + r → r ≤ deriv M.U w := fun w hw => hUz.trans (hanti.antitone hw)
  have hsubJ : Icc (z - r / 2) (z + r / 2) ⊆ auxGenJ M := by
    intro w hw
    exact aux_gen_mem_J.2 ⟨by linarith [hw.1], (hr.le.trans (hge w (by linarith [hw.2])))⟩
  have hUd := hM.agent_riskAverse.1
  have hmvt : ∀ u ∈ Icc (z - r / 2) (z + r / 2), ∀ v ∈ Icc (z - r / 2) (z + r / 2), u ≤ v →
      r * (v - u) ≤ M.U v - M.U u := by
    intro u hu v hv huv
    refine (convex_Icc (z - r / 2) (z + r / 2)).mul_sub_le_image_sub_of_le_deriv
      (aux_continuous_U hM).continuousOn hUd.differentiableOn ?_ u hu v hv huv
    intro w hw
    rw [interior_Icc] at hw
    exact hge w (by linarith [hw.2])
  have hzI : z ∈ Icc (z - r / 2) (z + r / 2) := ⟨by linarith, by linarith⟩
  have hloI : z - r / 2 ∈ Icc (z - r / 2) (z + r / 2) := ⟨le_rfl, by linarith⟩
  have hhiI : z + r / 2 ∈ Icc (z - r / 2) (z + r / 2) := ⟨by linarith, le_rfl⟩
  have h1 := hmvt z hzI (z + r / 2) hhiI (by linarith)
  have h2 := hmvt (z - r / 2) hloI z hzI (by linarith)
  have hya := abs_le.mp hy
  have hyI : y ∈ Icc (M.U (z - r / 2)) (M.U (z + r / 2)) := by
    constructor <;> nlinarith
  obtain ⟨w, hw, hwy⟩ := intermediate_value_Icc (by linarith : z - r / 2 ≤ z + r / 2)
    (aux_continuous_U hM).continuousOn hyI
  have hyJ : y ∈ M.U '' auxGenJ M := ⟨w, hsubJ hw, hwy⟩
  obtain ⟨hgJ, hgy⟩ := aux_gen_Uinv_spec hyJ
  have hmono := aux_gen_strictMonoOn_U_J hM
  have hgI : auxGenUinv M y ∈ Icc (z - r / 2) (z + r / 2) := by
    constructor
    · rw [← hmono.le_iff_le (hsubJ hloI) hgJ, hgy]; exact hyI.1
    · rw [← hmono.le_iff_le hgJ (hsubJ hhiI), hgy]; exact hyI.2
  refine ⟨hyJ, hgy, hgI, ?_⟩
  rw [le_div_iff₀ hr]
  rcases le_total (auxGenUinv M y) z with h | h
  · have := hmvt _ hgI z hzI h
    rw [hgy] at this
    have h0 : 0 ≤ r * (z - auxGenUinv M y) := mul_nonneg hr.le (by linarith)
    rw [abs_of_nonpos (by linarith : auxGenUinv M y - z ≤ 0),
      abs_of_nonpos (by linarith : y - M.U z ≤ 0)]
    linarith
  · have := hmvt z hzI _ hgI h
    rw [hgy] at this
    have h0 : 0 ≤ r * (auxGenUinv M y - z) := mul_nonneg hr.le (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ auxGenUinv M y - z),
      abs_of_nonneg (by linarith : 0 ≤ y - M.U z)]
    linarith

end J

section Meas

variable {M : SignalModel Y}

-- (Internal helper, not a book item.)
lemma aux_gen_aemeasurable_rule (hM : M.Standing) (hU : M.AgentMarginalUtilityNonneg)
    {σ : ℝ → Y → ℝ} (hσ : M.InClass σ) {b : ℝ} (hb : b ∈ M.A) :
    AEMeasurable (fun p => σ p.1 p.2) M.ν := by
  classical
  have hUmono := aux_gen_strictMonoOn_U_J hM
  have hfb := (hM.density b hb).1
  have hratio : (fun p => M.U (σ p.1 p.2) * M.f p.1 p.2 b) / (fun p => M.f p.1 p.2 b)
      =ᵐ[M.ν] fun p => M.U (σ p.1 p.2) := by
    filter_upwards [hM.support b hb] with p hp
    simp only [Pi.div_apply]
    rw [mul_div_assoc, div_self hp.ne', mul_one]
  have hκ : AEMeasurable (fun p => M.U (σ p.1 p.2)) M.ν :=
    (((hσ.2 b hb).aestronglyMeasurable.div₀ hfb.aestronglyMeasurable).aemeasurable).congr hratio
  have hmemJ : ∀ᵐ p ∂M.ν, σ p.1 p.2 ∈ auxGenJ M := by
    filter_upwards [hσ.1, hU] with p h1 h2
    exact aux_gen_mem_J.2 ⟨h1.1, h2 _ h1⟩
  have hJm := aux_gen_measurableSet_image_J hM
  have hκmem : ∀ᵐ p ∂M.ν, M.U (σ p.1 p.2) ∈ M.U '' auxGenJ M := by
    filter_upwards [hmemJ] with p hp using ⟨_, hp, rfl⟩
  have hA : AEMeasurable (auxGenUinv M)
      ((M.ν.map fun p => M.U (σ p.1 p.2)).restrict (M.U '' auxGenJ M)) :=
    aemeasurable_restrict_of_monotoneOn hJm (aux_gen_monotoneOn_Uinv hM)
  have hfull : ∀ᵐ y ∂(M.ν.map fun p => M.U (σ p.1 p.2)), y ∈ M.U '' auxGenJ M :=
    (ae_map_iff hκ hJm).mpr hκmem
  rw [Measure.restrict_eq_self_of_ae_mem hfull] at hA
  refine (hA.comp_aemeasurable hκ).congr ?_
  filter_upwards [hmemJ] with p hp
  exact aux_gen_Uinv_U hM hp

-- (Internal helper, not a book item.)
lemma aux_gen_aemeasurable_Uinv_comp (hM : M.Standing) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {κ : α → ℝ} (hκ : AEMeasurable κ μ) (hmem : ∀ᵐ p ∂μ, κ p ∈ M.U '' auxGenJ M) :
    AEMeasurable (fun p => auxGenUinv M (κ p)) μ := by
  have hJm := aux_gen_measurableSet_image_J hM
  have hA : AEMeasurable (auxGenUinv M) ((μ.map κ).restrict (M.U '' auxGenJ M)) :=
    aemeasurable_restrict_of_monotoneOn hJm (aux_gen_monotoneOn_Uinv hM)
  have hfull : ∀ᵐ y ∂(μ.map κ), y ∈ M.U '' auxGenJ M := (ae_map_iff hκ hJm).mpr hmem
  rw [Measure.restrict_eq_self_of_ae_mem hfull] at hA
  exact hA.comp_aemeasurable hκ

end Meas

section Reg

variable {M : SignalModel Y}

-- (Internal helper, not a book item.)
lemma aux_gen_agentEU_eq (hM : M.Standing) {σ : ℝ → Y → ℝ} {b : ℝ} (hb : b ∈ M.A)
    (hi : Integrable (fun p => M.U (σ p.1 p.2) * M.f p.1 p.2 b) M.ν) :
    M.agentEU σ b = (∫ p, M.U (σ p.1 p.2) * M.f p.1 p.2 b ∂M.ν) - M.V b := by
  have hj : Integrable (fun p => M.V b * M.f p.1 p.2 b) M.ν := (hM.density b hb).1.const_mul _
  unfold SignalModel.agentEU
  simp_rw [sub_mul]
  rw [integral_sub hi hj, integral_const_mul, (hM.density b hb).2, mul_one]

-- (Internal helper, not a book item.)
lemma aux_gen_hasDerivAt_agentEU (s : ℝ → ℝ) (a : ℝ) (hinterior : a ∈ interior M.A)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a) :
    HasDerivAt (M.agentEU (payoffOnly s)) 0 a := by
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
lemma aux_gen_integral_fa (hM : M.Standing) (s : ℝ → ℝ) (a : ℝ) (hinterior : a ∈ interior M.A)
    (hreg : M.DiffUnderIntegralAt s a) : ∫ p, M.fa p.1 p.2 a ∂M.ν = 0 := by
  have hA : M.A ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp hinterior
  have h2 : HasDerivWithinAt (fun b => ∫ p, M.f p.1 p.2 b ∂M.ν) 0 M.A a :=
    (hasDerivWithinAt_const a M.A (1 : ℝ)).congr_of_mem (fun b hb => (hM.density b hb).2)
      (interior_subset hinterior)
  exact (uniqueDiffWithinAt_of_mem_nhds hA).eq_deriv _ hreg.2.2.2.2.1 h2

-- (Internal helper, not a book item.)
lemma aux_gen_lowerTail_fa (hFa : M.FaNonpos) (s : ℝ → ℝ) (a : ℝ) (hinterior : a ∈ interior M.A)
    (hreg : M.DiffUnderIntegralAt s a) (t : ℝ) :
    ∫ p in Prod.fst ⁻¹' Iic t, M.fa p.1 p.2 a ∂M.ν ≤ 0 := by
  obtain ⟨D, hD, hD0⟩ := hFa a (interior_subset hinterior) t
  have := (uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hinterior)).eq_deriv _
    (hreg.2.2.2.1 t) hD
  linarith

-- (Internal helper, not a book item.)
lemma aux_gen_agent_marginal (hM : M.Standing) (hV : M.MarginalDisutilityPos) (s : ℝ → ℝ)
    (a : ℝ) (hsb : M.IsSecondBest s a) (hinterior : a ∈ interior M.A)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) :
    ∫ p, M.U (s p.1) * M.fa p.1 p.2 a ∂M.ν = derivWithin M.V M.A a := by
  have hA : M.A ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp hinterior
  have haA : a ∈ M.A := interior_subset hinterior
  have hW : ∀ b ∈ M.A, M.agentEU (payoffOnly s) b =
      (∫ p, M.U (s p.1) * M.f p.1 p.2 b ∂M.ν) - M.V b := fun b hb =>
    aux_gen_agentEU_eq hM hb (hsb.1.1.2 b hb)
  have hWd := (aux_gen_hasDerivAt_agentEU s a hinterior hquad hquadlb).hasDerivWithinAt
    (s := M.A)
  have hVd : HasDerivWithinAt M.V (derivWithin M.V M.A a) M.A a :=
    (hV a haA).1.hasDerivWithinAt
  have hsum : HasDerivWithinAt (fun b => M.agentEU (payoffOnly s) b + M.V b)
      (0 + derivWithin M.V M.A a) M.A a := hWd.add hVd
  have hcongr : HasDerivWithinAt (fun b => ∫ p, M.U (s p.1) * M.f p.1 p.2 b ∂M.ν)
      (0 + derivWithin M.V M.A a) M.A a :=
    hsum.congr_of_mem (fun b hb => by rw [hW b hb]; ring) haA
  have := (uniqueDiffWithinAt_of_mem_nhds hA).eq_deriv _ hreg.2.2.2.2.2.1 hcongr
  rw [this, zero_add]

-- (Internal helper, not a book item.)
lemma aux_gen_principal_rate_of_pos (s : ℝ → ℝ) (a : ℝ) (hinterior : a ∈ interior M.A)
    (hreg : M.DiffUnderIntegralAt s a)
    (hpos : 0 < ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) :
    ∃ γ > 0, ∃ r > 0, ∀ b ∈ M.A, a < b → b < a + r →
      M.principalEU (payoffOnly s) a + γ * (b - a) ≤ M.principalEU (payoffOnly s) b := by
  obtain ⟨r, hr, h⟩ := aux_gen_slope_rate (mem_interior_iff_mem_nhds.mp hinterior)
    hreg.2.2.2.2.2.2 hpos
  exact ⟨_, by linarith, r, hr, fun b _ hab hbr => h b hab hbr⟩

-- (Internal helper, not a book item.)
lemma aux_gen_integrable_near (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hreg : M.DiffUnderIntegralAt s a)
    (hD : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν ≠ 0) :
    ∀ᶠ b in 𝓝 a, Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν := by
  have hd : HasDerivAt (M.principalEU (payoffOnly s))
      (∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) a :=
    hreg.2.2.2.2.2.2.hasDerivAt (mem_interior_iff_mem_nhds.mp hinterior)
  have hne : ∀ᶠ b in 𝓝[≠] a, M.principalEU (payoffOnly s) b ≠ 0 :=
    hd.eventually_ne (c := 0) hD
  have hint : ∀ b, M.principalEU (payoffOnly s) b ≠ 0 →
      Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν := by
    intro b hb
    by_contra hni
    exact hb (integral_undef hni)
  have ha : Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 a) M.ν := hsb.1.2.1
  rw [eventually_nhdsWithin_iff] at hne
  filter_upwards [hne] with b hb
  by_cases hba : b = a
  · rw [hba]; exact ha
  · exact hint b (hb hba)

-- (Internal helper, not a book item.)
lemma aux_gen_principal_rate (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    (hFa : M.FaNonpos) (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a)
    (hsm : AEMeasurable (fun p => s p.1) M.ν) {S : Set ℝ} (hS : ∀ᵐ p ∂M.ν, p.1 ∈ S)
    (hGmono : MonotoneOn (fun x => M.G (x - s x)) S)
    (hcomon : ∀ x ∈ S, ∀ y ∈ S, M.G (x - s x) ≤ M.G (y - s y) → M.U (s x) ≤ M.U (s y))
    (hU0 : ∀ x ∈ S, M.U M.c ≤ M.U (s x)) (hG0 : ∀ x ∈ S, M.G (-M.d) ≤ M.G (x - s x)) :
    0 < ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν := by
  set g : ℝ × Y → ℝ := fun p => M.fa p.1 p.2 a with hgdef
  have hg : Integrable g M.ν := hreg.1
  have hg0 : ∫ p, g p ∂M.ν = 0 := aux_gen_integral_fa hM s a hinterior hreg
  have hlow : ∀ t, ∫ p in Prod.fst ⁻¹' Iic t, g p ∂M.ν ≤ 0 :=
    aux_gen_lowerTail_fa hFa s a hinterior hreg
  have hUc : Continuous M.U := hM.agent_riskAverse.1.continuous
  have hGc : Continuous M.G := hM.principal_concave.1.continuous
  set ψ₁ : ℝ → ℝ := fun x => M.U (s x) - M.U M.c with hψ₁
  set ψ₂ : ℝ → ℝ := fun x => M.G (x - s x) - M.G (-M.d) with hψ₂
  have hψ₁m : AEMeasurable (fun p => ψ₁ p.1) M.ν :=
    (hUc.measurable.comp_aemeasurable hsm).sub_const _
  have hψ₂m : AEMeasurable (fun p => ψ₂ p.1) M.ν :=
    (hGc.measurable.comp_aemeasurable (measurable_fst.aemeasurable.sub hsm)).sub_const _
  have hU : Integrable (fun p => M.U (s p.1) * g p) M.ν := hreg.2.1
  have hG : Integrable (fun p => M.G (p.1 - s p.1) * g p) M.ν := hreg.2.2.1
  have hψ₁g : Integrable (fun p => ψ₁ p.1 * g p) M.ν := by
    have := hU.sub (hg.const_mul (M.U M.c))
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [hψ₁, Pi.sub_apply]; ring
  have hψ₂g : Integrable (fun p => ψ₂ p.1 * g p) M.ν := by
    have := hG.sub (hg.const_mul (M.G (-M.d)))
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [hψ₂, Pi.sub_apply]; ring
  have hint₁ : ∫ p, ψ₁ p.1 * g p ∂M.ν = ∫ p, M.U (s p.1) * g p ∂M.ν := by
    have : (fun p => ψ₁ p.1 * g p) = fun p => M.U (s p.1) * g p - M.U M.c * g p := by
      ext p; simp only [hψ₁]; ring
    rw [this, integral_sub hU (hg.const_mul _), integral_const_mul, hg0, mul_zero, sub_zero]
  have hint₂ : ∫ p, ψ₂ p.1 * g p ∂M.ν = ∫ p, M.G (p.1 - s p.1) * g p ∂M.ν := by
    have : (fun p => ψ₂ p.1 * g p) = fun p => M.G (p.1 - s p.1) * g p - M.G (-M.d) * g p := by
      ext p; simp only [hψ₂]; ring
    rw [this, integral_sub hG (hg.const_mul _), integral_const_mul, hg0, mul_zero, sub_zero]
  have h1 : 0 < ∫ p, ψ₁ p.1 * g p ∂M.ν := by
    rw [hint₁, aux_gen_agent_marginal hM hV s a hsb hinterior hquad hquadlb hreg]
    exact (hV a (interior_subset hinterior)).2
  have hψ₂mono : MonotoneOn ψ₂ S := fun x hx y hy hxy => by
    simp only [hψ₂]; linarith [hGmono hx hy hxy]
  have hcomon' : ∀ x ∈ S, ∀ y ∈ S, ψ₂ x ≤ ψ₂ y → ψ₁ x ≤ ψ₁ y := fun x hx y hy hxy => by
    simp only [hψ₁, hψ₂] at hxy ⊢
    linarith [hcomon x hx y hy (by linarith)]
  have h2 := aux_gen_fosd_kernel_strict hg hg0 hlow hS hψ₁m hψ₂m hψ₂mono hcomon'
    (fun x hx => by simp only [hψ₁]; linarith [hU0 x hx])
    (fun x hx => by simp only [hψ₂]; linarith [hG0 x hx]) hψ₁g hψ₂g h1
  rw [hint₂] at h2
  exact h2

end Reg

section Cont

variable {M : SignalModel Y}

-- (Internal helper, not a book item.)
lemma aux_gen_continuousWithinAt_phi (hM : M.Standing) {b₀ : ℝ} (hb₀ : b₀ ∈ M.A)
    {η : ℝ × Y → ℝ} {C : ℝ} (hη : AEStronglyMeasurable η M.ν) (hηb : ∀ᵐ p ∂M.ν, |η p| ≤ C) :
    ContinuousWithinAt (fun b => ∫ p, η p * M.f p.1 p.2 b ∂M.ν) M.A b₀ := by
  have hmem : ∀ᶠ b in 𝓝[M.A] b₀, b ∈ M.A := self_mem_nhdsWithin
  refine aux_gen_scheffe_bounded (F := fun b p => M.f p.1 p.2 b) (f := fun p => M.f p.1 p.2 b₀)
    (hmem.mono fun b hb => (hM.density b hb).1) (hM.density b₀ hb₀).1
    (hmem.mono fun b hb => (hM.support b hb).mono fun p hp => hp.le)
    (hmem.mono fun b hb => by rw [(hM.density b hb).2, (hM.density b₀ hb₀).2])
    (Eventually.of_forall fun p =>
      (((hM.derivs_wellDefined b₀ hb₀).2 p.1 p.2).1.continuousWithinAt.tendsto)) hη hηb

-- (Internal helper, not a book item.)
lemma aux_gen_agentEU_continuousWithinAt (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    {σ : ℝ → Y → ℝ} {C : ℝ} (hσm : AEStronglyMeasurable (fun p => M.U (σ p.1 p.2)) M.ν)
    (hσb : ∀ᵐ p ∂M.ν, |M.U (σ p.1 p.2)| ≤ C) {b₀ : ℝ} (hb₀ : b₀ ∈ M.A) :
    ContinuousWithinAt (M.agentEU σ) M.A b₀ := by
  have h1 := aux_gen_continuousWithinAt_phi hM hb₀ hσm hσb
  have h2 := (hV b₀ hb₀).1.continuousWithinAt
  have key : ∀ b ∈ M.A,
      M.agentEU σ b = (∫ p, M.U (σ p.1 p.2) * M.f p.1 p.2 b ∂M.ν) - M.V b := by
    intro b hb
    exact aux_gen_agentEU_eq hM hb ((hM.density b hb).1.bdd_mul hσm
      (hσb.mono fun p hp => by simpa [Real.norm_eq_abs] using hp))
  refine (h1.sub h2).congr_of_eventuallyEq ?_ (key b₀ hb₀)
  filter_upwards [self_mem_nhdsWithin] with b hb using key b hb

end Cont

end SignalModel

end Papers.Holmstrom1979
