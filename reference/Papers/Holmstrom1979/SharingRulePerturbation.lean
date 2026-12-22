/-
Holmström (1979), "Moral Hazard and Observability": *Proposition 3.*, printed p. 84; *Proof:*,
printed pp. 85–86. Full reference: `papers/README.md`.
-/
import Papers.Holmstrom1979.GeneralSignalModel

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y]

-- (Internal helper, not a book item.)
structure AuxGenSetup (M : SignalModel Y) (s : ℝ → ℝ) (a : ℝ) (D : Set ℝ) : Prop where
  std : M.Standing
  sb : M.IsSecondBest s a
  band : M.StrictlyInsideBand s
  hU : M.AgentMarginalUtilityNonneg
  int : a ∈ interior M.A
  reg : M.DiffUnderIntegralAt s a
  DA : D ⊆ M.A
  AD : M.A ⊆ closure D
  Dc : D.Countable

-- (Internal helper, not a book item.)
noncomputable def auxGenMrs (M : SignalModel Y) (s : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv M.G (x - s x) / deriv M.U (s x)

-- (Internal helper, not a book item.)
def auxGenGood (M : SignalModel Y) (s : ℝ → ℝ) (a : ℝ) (D : Set ℝ) (n : ℕ) : Set (ℝ × Y) :=
  {p | |p.1| ≤ (n : ℝ) + 1 ∧ M.c + ((n : ℝ) + 1)⁻¹ ≤ s p.1 ∧
    s p.1 + ((n : ℝ) + 1)⁻¹ ≤ M.d + p.1 ∧
    ((n : ℝ) + 1)⁻¹ ≤ deriv M.U (s p.1 + ((n : ℝ) + 1)⁻¹) ∧ |auxGenMrs M s p.1| ≤ (n : ℝ) + 1 ∧
    ∀ b ∈ D, |b - a| < ((n : ℝ) + 1)⁻¹ →
      |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)| ≤
        ((n : ℝ) + 1) * (b - a) ^ 2 * M.f p.1 p.2 a}

-- (Internal helper, not a book item.)
noncomputable def auxGenPert (M : SignalModel Y) (s : ℝ → ℝ) (η : ℝ × Y → ℝ) (t : ℝ) :
    ℝ → Y → ℝ :=
  fun x y => auxGenUinv M (M.U (s x) + t * η (x, y))

namespace AuxGenSetup

variable {M : SignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxGenSetup M s a D)
include H

-- (Internal helper, not a book item.)
lemma haA : a ∈ M.A := interior_subset H.int

-- (Internal helper, not a book item.)
lemma hsm : AEMeasurable (fun p => s p.1) M.ν :=
  aux_gen_aemeasurable_rule H.std H.hU H.sb.1.1 H.haA

-- (Internal helper, not a book item.)
lemma s_mem_J : ∀ᵐ p ∂M.ν, s p.1 ∈ auxGenJ M := by
  filter_upwards [H.sb.1.1.1, H.hU] with p h1 h2
  exact aux_gen_mem_J.2 ⟨h1.1, h2 _ h1⟩

-- (Internal helper, not a book item.)
lemma aestr_f {b : ℝ} (hb : b ∈ M.A) : AEStronglyMeasurable (fun p => M.f p.1 p.2 b) M.ν :=
  (H.std.density b hb).1.aestronglyMeasurable

-- (Internal helper, not a book item.)
lemma aemeas_mrs : AEMeasurable (fun p : ℝ × Y => auxGenMrs M s p.1) M.ν := by
  have hG' : Continuous (deriv M.G) := H.std.principal_concave.2.1.continuous
  have hU' : Continuous (deriv M.U) := H.std.agent_riskAverse.2.1.continuous
  unfold auxGenMrs
  exact (hG'.measurable.comp_aemeasurable (measurable_fst.aemeasurable.sub H.hsm)).div
    (hU'.measurable.comp_aemeasurable H.hsm)

-- (Internal helper, not a book item.)
lemma good_mono : Monotone (auxGenGood M s a D) := by
  intro m n hmn p hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := inv_anti₀ hpos hmn'
  have hinv0 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  refine ⟨h1.trans hmn', by linarith, by linarith, ?_, h5.trans hmn', ?_⟩
  · have := (aux_strictAnti_deriv_U H.std).antitone
      (show s p.1 + ((n : ℝ) + 1)⁻¹ ≤ s p.1 + ((m : ℝ) + 1)⁻¹ by linarith)
    linarith
  · intro b hb hab
    have h := h6 b hb (lt_of_lt_of_le hab hinv)
    refine h.trans ?_
    have hfa : 0 ≤ M.f p.1 p.2 a ∨ M.f p.1 p.2 a < 0 := le_or_gt 0 _
    rcases hfa with hfa | hfa
    · gcongr
    · have : |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)| ≥ 0 := abs_nonneg _
      nlinarith [sq_nonneg (b - a), abs_nonneg (M.f p.1 p.2 b - M.f p.1 p.2 a -
        M.fa p.1 p.2 a * (b - a))]

-- (Internal helper, not a book item.)
lemma good_null (n : ℕ) : NullMeasurableSet (auxGenGood M s a D n) M.ν := by
  set r : ℝ := ((n : ℝ) + 1)⁻¹ with hr
  have hU' : Continuous (deriv M.U) := H.std.agent_riskAverse.2.1.continuous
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
  have n4 : NullMeasurableSet {p : ℝ × Y | r ≤ deriv M.U (s p.1 + r)} M.ν :=
    aestronglyMeasurable_const.nullMeasurableSet_le
      (hU'.measurable.comp_aemeasurable (hs.add_const r)).aestronglyMeasurable
  have n5 : NullMeasurableSet {p : ℝ × Y | |auxGenMrs M s p.1| ≤ (n : ℝ) + 1} M.ν :=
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
      have hfa' := H.reg.1.aemeasurable
      exact (continuous_abs.measurable.comp_aemeasurable
        ((hfb.sub hfa).sub (hfa'.mul_const (b - a)))).aestronglyMeasurable.nullMeasurableSet_le
        (hfa.const_mul (((n : ℝ) + 1) * (b - a) ^ 2)).aestronglyMeasurable
    · simp only [hab, false_implies, setOf_true]
      exact nullMeasurableSet_univ
  exact n1.inter (n2.inter (n3.inter (n4.inter (n5.inter n6))))

-- (Internal helper, not a book item.)
lemma good_cover : ∀ᵐ p ∂M.ν, ∃ n, p ∈ auxGenGood M s a D n := by
  have hanti := aux_strictAnti_deriv_U H.std
  have hU'c : Continuous (deriv M.U) := H.std.agent_riskAverse.2.1.continuous
  obtain ⟨r₀, hr₀, hnhds⟩ := aux_mem_nhds_of_mem_interior H.int
  have hAa : M.A ∈ 𝓝 a := mem_interior_iff_mem_nhds.1 H.int
  filter_upwards [H.std.support a H.haA, H.band, H.hU] with p hfa hb hU
  obtain ⟨Ct, rT, hrT, hT⟩ := aux_taylor_bound (φ := fun b => M.f p.1 p.2 b)
    (φ' := fun b => M.fa p.1 p.2 b) (φ'' := M.faa p.1 p.2 a) hr₀
    (fun t ht =>
      ((H.std.derivs_wellDefined t (mem_of_mem_nhds (hnhds t ht))).2 p.1 p.2).1.hasDerivAt
        (hnhds t ht))
    (((H.std.derivs_wellDefined a H.haA).2 p.1 p.2).2.hasDerivAt hAa)
  have hUs : 0 < deriv M.U (s p.1) :=
    lt_of_le_of_lt (hU (M.d + p.1) ⟨by linarith [hb.1, hb.2], le_rfl⟩) (hanti hb.2)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.continuousAt_iff.1 hU'c.continuousAt (deriv M.U (s p.1) / 2)
    (by linarith)
  set L : ℝ := max (max (max |p.1| (1 / (s p.1 - M.c))) (max (1 / (M.d + p.1 - s p.1)) (2 / ρ)))
    (max (max (2 / deriv M.U (s p.1)) |auxGenMrs M s p.1|) (max (Ct / M.f p.1 p.2 a) (1 / rT)))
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
  have hL5 : 2 / deriv M.U (s p.1) ≤ L :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hL6 : |auxGenMrs M s p.1| ≤ L :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hL7 : Ct / M.f p.1 p.2 a ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL8 : 1 / rT ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hr1 := hrle _ hsc hL2
  have hr2 := hrle _ hds hL3
  have hr3 : K⁻¹ < ρ / 2 := hrle _ (by linarith) (by rw [one_div_div]; exact hL4)
  have hr4 : K⁻¹ < deriv M.U (s p.1) / 2 := hrle _ (by linarith) (by rw [one_div_div]; exact hL5)
  have hr5 := hrle _ hrT hL8
  have hKinv : 0 < K⁻¹ := inv_pos.2 hKpos
  refine ⟨by linarith, by linarith, by linarith, ?_, by linarith, ?_⟩
  · have hd : dist (s p.1 + K⁻¹) (s p.1) < ρ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hKinv]; linarith
    have := hρU hd
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).1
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
lemma good_taylor {n : ℕ} {p : ℝ × Y} (hp : p ∈ auxGenGood M s a D n) {b : ℝ} (hb : b ∈ M.A)
    (hab : |b - a| < ((n : ℝ) + 1)⁻¹) :
    |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)| ≤
      ((n : ℝ) + 1) * (b - a) ^ 2 * M.f p.1 p.2 a := by
  have hcont : ContinuousOn (fun b => M.f p.1 p.2 b) M.A :=
    fun b hb => ((H.std.derivs_wellDefined b hb).2 p.1 p.2).1.continuousWithinAt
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
    exact hp.2.2.2.2.2 b' hb'D this

end AuxGenSetup

end SignalModel

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxGenSetup

variable {M : SignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxGenSetup M s a D)
include H

omit H in
-- (Internal helper, not a book item.)
lemma pert_apply (η : ℝ × Y → ℝ) (t : ℝ) (p : ℝ × Y) :
    auxGenPert M s η t p.1 p.2 = auxGenUinv M (M.U (s p.1) + t * η p) := rfl

-- (Internal helper, not a book item.)
lemma pert_ae {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) :
    ∀ᵐ p ∂M.ν, M.U (s p.1) + t * η p ∈ M.U '' auxGenJ M ∧
      M.U (auxGenPert M s η t p.1 p.2) = M.U (s p.1) + t * η p ∧
      auxGenPert M s η t p.1 p.2 ∈ auxGenJ M ∧
      auxGenPert M s η t p.1 p.2 ≤ M.d + p.1 ∧
      |auxGenPert M s η t p.1 p.2 - s p.1| ≤ ((n : ℝ) + 1) * (|t| * |η p|) ∧
      (p ∉ auxGenGood M s a D n → auxGenPert M s η t p.1 p.2 = s p.1) := by
  filter_upwards [hC, hn, H.s_mem_J, H.sb.1.1.1] with p hCp hnp hsJ hsI
  rw [pert_apply]
  by_cases hp : p ∈ auxGenGood M s a D n
  · have hp' := hp
    obtain ⟨-, h2, h3, h4, -, -⟩ := hp
    set r : ℝ := ((n : ℝ) + 1)⁻¹ with hr
    have hrpos : 0 < r := by positivity
    have hy : |M.U (s p.1) + t * η p - M.U (s p.1)| ≤ r ^ 2 / 2 := by
      rw [add_sub_cancel_left, abs_mul]
      calc |t| * |η p| ≤ |t| * (C + 1) := by gcongr; linarith
        _ ≤ r ^ 2 / 2 := ht
    obtain ⟨hyJ, hUy, hgI, hgl⟩ := aux_gen_window H.std hrpos h2 h4 hy
    obtain ⟨hgJ, -⟩ := aux_gen_Uinv_spec hyJ
    refine ⟨hyJ, hUy, hgJ, by linarith [hgI.2], ?_, fun h => absurd hp' h⟩
    · rw [add_sub_cancel_left, abs_mul] at hgl
      have : |t| * |η p| / r = ((n : ℝ) + 1) * (|t| * |η p|) := by
        rw [hr, div_inv_eq_mul]; ring
      linarith
  · have h0 : η p = 0 := hnp hp
    rw [h0, mul_zero, add_zero, aux_gen_Uinv_U H.std hsJ]
    exact ⟨⟨_, hsJ, rfl⟩, rfl, hsJ, hsI.2, by simp, fun _ => rfl⟩

-- (Internal helper, not a book item.)
lemma pert_aemeasurable {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) :
    AEMeasurable (fun p => auxGenPert M s η t p.1 p.2) M.ν := by
  have hκ : AEMeasurable (fun p => M.U (s p.1) + t * η p) M.ν :=
    ((aux_continuous_U H.std).measurable.comp_aemeasurable H.hsm).add
      (hηm.aemeasurable.const_mul t)
  have hmem : ∀ᵐ p ∂M.ν, M.U (s p.1) + t * η p ∈ M.U '' auxGenJ M := by
    filter_upwards [H.pert_ae hC hn ht] with p hp using hp.1
  exact aux_gen_aemeasurable_Uinv_comp H.std hκ hmem

-- (Internal helper, not a book item.)
lemma integrable_eta_f {η : ℝ × Y → ℝ} {C : ℝ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) {b : ℝ} (hb : b ∈ M.A) :
    Integrable (fun p => η p * M.f p.1 p.2 b) M.ν :=
  (H.std.density b hb).1.bdd_mul hηm (c := C) (hC.mono fun p hp => by rwa [Real.norm_eq_abs])

-- (Internal helper, not a book item.)
lemma pert_inClass {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) : M.InClass (auxGenPert M s η t) := by
  refine ⟨?_, fun b hb => ?_⟩
  · filter_upwards [H.pert_ae hC hn ht] with p hp
    exact ⟨(aux_gen_mem_J.1 hp.2.2.1).1, hp.2.2.2.1⟩
  · have h1 : Integrable (fun p => M.U (s p.1) * M.f p.1 p.2 b +
        t * (η p * M.f p.1 p.2 b)) M.ν :=
      (H.sb.1.1.2 b hb).add ((H.integrable_eta_f hηm hC hb).const_mul t)
    refine h1.congr ?_
    filter_upwards [H.pert_ae hC hn ht] with p hp
    rw [hp.2.1]; ring

-- (Internal helper, not a book item.)
lemma pert_agentEU {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {b : ℝ} (hb : b ∈ M.A) :
    M.agentEU (auxGenPert M s η t) b =
      M.agentEU (payoffOnly s) b + t * ∫ p, η p * M.f p.1 p.2 b ∂M.ν := by
  rw [aux_gen_agentEU_eq H.std hb ((H.pert_inClass hηm hC hn ht).2 b hb),
    aux_gen_agentEU_eq H.std hb (H.sb.1.1.2 b hb)]
  have h1 : ∫ p, M.U (auxGenPert M s η t p.1 p.2) * M.f p.1 p.2 b ∂M.ν =
      ∫ p, (M.U (s p.1) * M.f p.1 p.2 b + t * (η p * M.f p.1 p.2 b)) ∂M.ν := by
    refine integral_congr_ae ?_
    filter_upwards [H.pert_ae hC hn ht] with p hp
    rw [hp.2.1]; ring
  have hs' : Integrable (fun p => M.U (s p.1) * M.f p.1 p.2 b) M.ν := H.sb.1.1.2 b hb
  rw [h1, integral_add hs' ((H.integrable_eta_f hηm hC hb).const_mul t), integral_const_mul]
  simp only [payoffOnly]
  ring

-- (Internal helper, not a book item.)
lemma pert_principal_ae {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η p = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ t, |t| ≤ τ → ∀ᵐ p ∂M.ν,
      |M.G (p.1 - auxGenPert M s η t p.1 p.2) - M.G (p.1 - s p.1) +
        t * (auxGenMrs M s p.1 * η p)| ≤ ε * |t| := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨δ, hδ, hexp⟩ := aux_gen_expansion H.std.principal_concave.1 H.std.agent_riskAverse.1
    H.std.principal_concave.2.1.continuous H.std.agent_riskAverse.2.1.continuous M.c (M.d + K) K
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
  by_cases hpg : p ∈ auxGenGood M s a D n
  · obtain ⟨hx, h2, h3, h4, h5, -⟩ := hpg
    have hKi : 0 < K⁻¹ := inv_pos.2 hKpos
    have hUz : 0 < deriv M.U (s p.1) := by
      have := (aux_strictAnti_deriv_U H.std).antitone
        (show s p.1 ≤ s p.1 + K⁻¹ by linarith)
      linarith
    have hmz : auxGenMrs M s p.1 * deriv M.U (s p.1) = deriv M.G (p.1 - s p.1) := by
      unfold auxGenMrs; field_simp
    have hzI : s p.1 ∈ Icc M.c (M.d + K) := ⟨by linarith, by linarith [(abs_le.1 hx).2]⟩
    have hzz' : |auxGenPert M s η t p.1 p.2 - s p.1| ≤ δ := by
      refine hp.2.2.2.2.1.trans ?_
      calc K * (|t| * |η p|) ≤ K * (|t| * C) := by gcongr
        _ ≤ δ := ht2
    have key := hexp p.1 (s p.1) (auxGenPert M s η t p.1 p.2) (auxGenMrs M s p.1) hx hzI hzz'
      h5 hmz
    rw [hp.2.1, add_sub_cancel_left] at key
    have e : M.G (p.1 - auxGenPert M s η t p.1 p.2) - M.G (p.1 - s p.1) +
        t * (auxGenMrs M s p.1 * η p) = M.G (p.1 - auxGenPert M s η t p.1 p.2) -
        M.G (p.1 - s p.1) + auxGenMrs M s p.1 * (t * η p) := by ring
    rw [e]
    refine key.trans ?_
    calc ε / (K * (C + 1)) * |auxGenPert M s η t p.1 p.2 - s p.1|
        ≤ ε / (K * (C + 1)) * (K * (|t| * C)) := by
          gcongr
          calc |auxGenPert M s η t p.1 p.2 - s p.1| ≤ K * (|t| * |η p|) := hp.2.2.2.2.1
            _ ≤ K * (|t| * C) := by gcongr
      _ = ε * |t| * (C / (C + 1)) := by field_simp
      _ ≤ ε * |t| * 1 := by
          gcongr
          rw [div_le_one hC1]; linarith
      _ = ε * |t| := mul_one _
  · rw [hp.2.2.2.2.2 hpg, hnp hpg]
    simp only [sub_self, mul_zero, add_zero, abs_zero]
    positivity

-- (Internal helper, not a book item.)
lemma pert_principal {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 0, ∀ b ∈ M.A, Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν →
      Integrable (fun p => M.G (p.1 - auxGenPert M s η t p.1 p.2) * M.f p.1 p.2 b) M.ν ∧
      |M.principalEU (auxGenPert M s η t) b - M.principalEU (payoffOnly s) b +
        t * ∫ p, auxGenMrs M s p.1 * η p * M.f p.1 p.2 b ∂M.ν| ≤ ε * |t| := by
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
  have hGc := aux_continuous_G H.std
  set σ := auxGenPert M s η t with hσ
  set R : ℝ × Y → ℝ := fun p => M.G (p.1 - σ p.1 p.2) - M.G (p.1 - s p.1) +
    t * (auxGenMrs M s p.1 * η p) with hRdef
  have hRm : AEStronglyMeasurable R M.ν := by
    have h1 : AEMeasurable (fun p : ℝ × Y => M.G (p.1 - σ p.1 p.2)) M.ν :=
      hGc.measurable.comp_aemeasurable (measurable_fst.aemeasurable.sub hσm)
    have h2 : AEMeasurable (fun p : ℝ × Y => M.G (p.1 - s p.1)) M.ν :=
      hGc.measurable.comp_aemeasurable (measurable_fst.aemeasurable.sub H.hsm)
    exact ((h1.sub h2).add ((H.aemeas_mrs.mul hηm.aemeasurable).const_mul t)).aestronglyMeasurable
  have hfb := (H.std.density b hb).1
  have hRf : Integrable (fun p => R p * M.f p.1 p.2 b) M.ν :=
    hfb.bdd_mul hRm (c := ε * |t|) (hRt.mono fun p hp => by rwa [Real.norm_eq_abs])
  have hmη : Integrable (fun p => auxGenMrs M s p.1 * η p * M.f p.1 p.2 b) M.ν := by
    refine hfb.bdd_mul (H.aemeas_mrs.mul hηm.aemeasurable).aestronglyMeasurable (c := K * C) ?_
    filter_upwards [hC, hn] with p hCp hnp
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hpg : p ∈ auxGenGood M s a D n
    · exact mul_le_mul hpg.2.2.2.2.1 hCp (abs_nonneg _) hKpos.le
    · rw [hnp hpg, abs_zero, mul_zero]; positivity
  have hpt : (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 b) = fun p =>
      M.G (p.1 - s p.1) * M.f p.1 p.2 b - t * (auxGenMrs M s p.1 * η p * M.f p.1 p.2 b) +
        R p * M.f p.1 p.2 b := by
    funext p; simp only [hRdef]; ring
  have hint : Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 b) M.ν := by
    rw [hpt]; exact (hGs.sub (hmη.const_mul t)).add hRf
  refine ⟨hint, ?_⟩
  have hP : M.principalEU σ b = M.principalEU (payoffOnly s) b -
      t * (∫ p, auxGenMrs M s p.1 * η p * M.f p.1 p.2 b ∂M.ν) +
        ∫ p, R p * M.f p.1 p.2 b ∂M.ν := by
    have hA : Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b -
        t * (auxGenMrs M s p.1 * η p * M.f p.1 p.2 b)) M.ν := hGs.sub (hmη.const_mul t)
    unfold SignalModel.principalEU
    rw [hpt, integral_add hA hRf, integral_sub hGs (hmη.const_mul t), integral_const_mul]
    rfl
  rw [hP]
  have e : M.principalEU (payoffOnly s) b - t * (∫ p, auxGenMrs M s p.1 * η p *
      M.f p.1 p.2 b ∂M.ν) + (∫ p, R p * M.f p.1 p.2 b ∂M.ν) - M.principalEU (payoffOnly s) b +
      t * ∫ p, auxGenMrs M s p.1 * η p * M.f p.1 p.2 b ∂M.ν =
      ∫ p, R p * M.f p.1 p.2 b ∂M.ν := by ring
  rw [e]
  have hbound : ∀ᵐ p ∂M.ν, ‖R p * M.f p.1 p.2 b‖ ≤ ε * |t| * M.f p.1 p.2 b := by
    filter_upwards [hRt, H.std.support b hb] with p hp hfp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp]
    exact mul_le_mul_of_nonneg_right hp hfp.le
  have := norm_integral_le_of_norm_le (hfb.const_mul (ε * |t|)) hbound
  rw [integral_const_mul, (H.std.density b hb).2, mul_one, Real.norm_eq_abs] at this
  exact this

-- (Internal helper, not a book item.)
lemma phi_abs_le {η : ℝ × Y → ℝ} {C : ℝ} (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) {b : ℝ} (hb : b ∈ M.A) :
    |∫ p, η p * M.f p.1 p.2 b ∂M.ν| ≤ C := by
  have hfb := (H.std.density b hb).1
  have hbound : ∀ᵐ p ∂M.ν, ‖η p * M.f p.1 p.2 b‖ ≤ C * M.f p.1 p.2 b := by
    filter_upwards [hC, H.std.support b hb] with p hp hfp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp]
    exact mul_le_mul_of_nonneg_right hp hfp.le
  have := norm_integral_le_of_norm_le (hfb.const_mul C) hbound
  rwa [integral_const_mul, (H.std.density b hb).2, mul_one, Real.norm_eq_abs] at this

-- (Internal helper, not a book item.)
lemma phi_taylor {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxGenGood M s a D n → η p = 0) {b : ℝ} (hb : b ∈ M.A)
    (hab : |b - a| < ((n : ℝ) + 1)⁻¹) :
    |(∫ p, η p * M.f p.1 p.2 b ∂M.ν) - (∫ p, η p * M.f p.1 p.2 a ∂M.ν) -
      (∫ p, η p * M.fa p.1 p.2 a ∂M.ν) * (b - a)| ≤ ((n : ℝ) + 1) * C * (b - a) ^ 2 := by
  have hi1 := H.integrable_eta_f hηm hC hb
  have hi2 := H.integrable_eta_f hηm hC H.haA
  have hi3 : Integrable (fun p => η p * M.fa p.1 p.2 a) M.ν :=
    H.reg.1.bdd_mul hηm (c := C) (hC.mono fun p hp => by rwa [Real.norm_eq_abs])
  have e : (∫ p, η p * M.f p.1 p.2 b ∂M.ν) - (∫ p, η p * M.f p.1 p.2 a ∂M.ν) -
      (∫ p, η p * M.fa p.1 p.2 a ∂M.ν) * (b - a) =
      ∫ p, η p * (M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)) ∂M.ν := by
    have hi12 : Integrable (fun p => η p * M.f p.1 p.2 b - η p * M.f p.1 p.2 a) M.ν :=
      hi1.sub hi2
    have hi3' : Integrable (fun p => η p * M.fa p.1 p.2 a * (b - a)) M.ν := hi3.mul_const _
    rw [← integral_sub hi1 hi2, ← integral_mul_const, ← integral_sub hi12 hi3']
    congr 1; funext p; ring
  rw [e]
  have hfa := (H.std.density a H.haA).1
  have hbound : ∀ᵐ p ∂M.ν, ‖η p * (M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a))‖ ≤
      C * (((n : ℝ) + 1) * (b - a) ^ 2) * M.f p.1 p.2 a := by
    filter_upwards [hC, hn, H.std.support a H.haA] with p hCp hnp hfp
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hpg : p ∈ auxGenGood M s a D n
    · have ht := H.good_taylor hpg hb hab
      calc |η p| * |M.f p.1 p.2 b - M.f p.1 p.2 a - M.fa p.1 p.2 a * (b - a)|
          ≤ C * (((n : ℝ) + 1) * (b - a) ^ 2 * M.f p.1 p.2 a) :=
            mul_le_mul hCp ht (abs_nonneg _) hC0
        _ = C * (((n : ℝ) + 1) * (b - a) ^ 2) * M.f p.1 p.2 a := by ring
    · rw [hnp hpg, abs_zero, zero_mul]; positivity
  have := norm_integral_le_of_norm_le (hfa.const_mul (C * (((n : ℝ) + 1) * (b - a) ^ 2))) hbound
  rw [integral_const_mul, (H.std.density a H.haA).2, mul_one, Real.norm_eq_abs] at this
  calc _ ≤ C * (((n : ℝ) + 1) * (b - a) ^ 2) := this
    _ = ((n : ℝ) + 1) * C * (b - a) ^ 2 := by ring

end AuxGenSetup

end SignalModel

end Papers.Holmstrom1979
