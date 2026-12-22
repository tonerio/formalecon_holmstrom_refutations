/-
Holmström (1979), "Moral Hazard and Observability": *Proposition 3.*, printed p. 84; *Proof:*,
printed pp. 85–86. Full reference: `papers/README.md`.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Layercake

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_gen_scheffe {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → X → ℝ} {f : X → ℝ}
    (hF : ∀ᶠ i in l, Integrable (F i) μ) (hf : Integrable f μ)
    (hF0 : ∀ᶠ i in l, ∀ᵐ x ∂μ, 0 ≤ F i x) (hint : ∀ᶠ i in l, ∫ x, F i x ∂μ = ∫ x, f x ∂μ)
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
  have hEq : ∀ᶠ i in l, ∫ x, |F i x - f x| ∂μ = 2 * ∫ x, max (f x - F i x) 0 ∂μ := by
    filter_upwards [hF, hint] with i hi hint_i
    have hpt : ∀ x, |F i x - f x| = (F i x - f x) + 2 * max (f x - F i x) 0 := by
      intro x
      rcases le_total (F i x) (f x) with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    have hi2 : Integrable (fun x => max (f x - F i x) 0) μ := (hf.sub hi).pos_part
    simp_rw [hpt]
    have hadd := integral_add (μ := μ) (f := fun x => F i x - f x)
      (g := fun x => 2 * max (f x - F i x) 0) (hi.sub hf) (hi2.const_mul 2)
    rw [hadd, integral_sub hi hf, hint_i, sub_self, zero_add, integral_const_mul]
  have := hP.const_mul 2
  rw [mul_zero] at this
  exact this.congr' (hEq.mono fun i hi => hi.symm)

-- (Internal helper, not a book item.)
lemma aux_gen_scheffe_bounded {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → X → ℝ} {f : X → ℝ}
    (hF : ∀ᶠ i in l, Integrable (F i) μ) (hf : Integrable f μ)
    (hF0 : ∀ᶠ i in l, ∀ᵐ x ∂μ, 0 ≤ F i x) (hint : ∀ᶠ i in l, ∫ x, F i x ∂μ = ∫ x, f x ∂μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x)))
    {η : X → ℝ} {C : ℝ} (hη : AEStronglyMeasurable η μ) (hηb : ∀ᵐ x ∂μ, |η x| ≤ C) :
    Tendsto (fun i => ∫ x, η x * F i x ∂μ) l (𝓝 (∫ x, η x * f x ∂μ)) := by
  have hS := aux_gen_scheffe hF hf hF0 hint hlim
  have hηf : Integrable (fun x => η x * f x) μ :=
    hf.bdd_mul hη (c := C) (by simpa [Real.norm_eq_abs] using hηb)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hC : Tendsto (fun i => C * ∫ x, |F i x - f x| ∂μ) l (𝓝 0) := by
    simpa using hS.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hC
  filter_upwards [hF] with i hi
  have hηF : Integrable (fun x => η x * F i x) μ :=
    hi.bdd_mul hη (c := C) (by simpa [Real.norm_eq_abs] using hηb)
  rw [← integral_sub hηF hηf, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
  · exact Eventually.of_forall fun x => norm_nonneg _
  · exact ((hi.sub hf).abs.const_mul C)
  · filter_upwards [hηb] with x hx
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

section FOSD

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure (ℝ × Y)} {g : ℝ × Y → ℝ}

-- (Internal helper, not a book item.)
lemma aux_gen_fosd_Iio_nonpos (hg : Integrable g ν)
    (hlow : ∀ t, ∫ p in Prod.fst ⁻¹' Iic t, g p ∂ν ≤ 0) (c : ℝ) :
    ∫ p in Prod.fst ⁻¹' Iio c, g p ∂ν ≤ 0 := by
  set u : ℕ → ℝ := fun n => c - 1 / ((n : ℝ) + 1) with hu
  have hu_lt : ∀ n, u n < c := fun n => by
    simp only [hu]; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hu_lim : Tendsto u atTop (𝓝 c) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub c
    simpa [hu] using this
  have hU : ⋃ n, Iic (u n) = Iio c := iUnion_Iic_eq_Iio_of_lt_of_tendsto hu_lt hu_lim
  have hmono : Monotone (fun n => Prod.fst ⁻¹' Iic (u n) : ℕ → Set (ℝ × Y)) := by
    intro m n hmn
    apply preimage_mono
    apply Iic_subset_Iic.mpr
    simp only [hu]
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hlim := tendsto_setIntegral_of_monotone (μ := ν) (f := g)
    (fun n => measurable_fst measurableSet_Iic) hmono hg.integrableOn
  rw [← preimage_iUnion, hU] at hlim
  exact le_of_tendsto' hlim (fun n => hlow (u n))

-- (Internal helper, not a book item.)
lemma aux_gen_fosd_lowerSet_nonpos (hg : Integrable g ν) (hg0 : ∫ p, g p ∂ν = 0)
    (hlow : ∀ t, ∫ p in Prod.fst ⁻¹' Iic t, g p ∂ν ≤ 0) {L : Set ℝ} (hL : IsLowerSet L) :
    ∫ p in Prod.fst ⁻¹' L, g p ∂ν ≤ 0 := by
  rcases L.eq_empty_or_nonempty with h | hne
  · simp [h]
  by_cases hbdd : BddAbove L
  · have hsub : Iio (sSup L) ⊆ L := fun y hy => by
      obtain ⟨x, hx, hyx⟩ := exists_lt_of_lt_csSup hne hy
      exact hL hyx.le hx
    have hsup : L ⊆ Iic (sSup L) := fun x hx => le_csSup hbdd hx
    by_cases hc : sSup L ∈ L
    · have hEq : L = Iic (sSup L) := by
        refine subset_antisymm hsup fun y hy => ?_
        have hy' : y ≤ sSup L := hy
        rcases eq_or_lt_of_le hy' with h | h
        · rw [h]; exact hc
        · exact hsub h
      rw [hEq]; exact hlow _
    · have hEq : L = Iio (sSup L) := by
        refine subset_antisymm (fun x hx => ?_) hsub
        have h1 : x ≤ sSup L := hsup hx
        have h2 : x ≠ sSup L := fun h => hc (h ▸ hx)
        exact lt_of_le_of_ne h1 h2
      rw [hEq]; exact aux_gen_fosd_Iio_nonpos hg hlow _
  · have hEq : L = univ := eq_univ_of_forall fun y => by
      obtain ⟨x, hx, hyx⟩ := not_bddAbove_iff.mp hbdd y
      exact hL hyx.le hx
    rw [hEq, preimage_univ, setIntegral_univ, hg0]

-- (Internal helper, not a book item.)
lemma aux_gen_fosd_upperLevel_nonneg_on (hg : Integrable g ν) (hg0 : ∫ p, g p ∂ν = 0)
    (hlow : ∀ t, ∫ p in Prod.fst ⁻¹' Iic t, g p ∂ν ≤ 0) {S : Set ℝ} (hS : ∀ᵐ p ∂ν, p.1 ∈ S)
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ S) (t : ℝ) :
    0 ≤ ∫ p in {p : ℝ × Y | t < ψ p.1}, g p ∂ν := by
  set V : Set ℝ := {x | ∃ y ∈ S, y ≤ x ∧ t < ψ y} with hV
  have hVup : IsUpperSet V := fun x x' hxx' ⟨y, hyS, hyx, hty⟩ => ⟨y, hyS, hyx.trans hxx', hty⟩
  have hVm : MeasurableSet V := hVup.ordConnected.measurableSet
  have hae : {p : ℝ × Y | t < ψ p.1} =ᵐ[ν] (Prod.fst ⁻¹' V : Set (ℝ × Y)) := by
    filter_upwards [hS] with p hp
    apply propext
    constructor
    · intro h; exact ⟨p.1, hp, le_rfl, h⟩
    · rintro ⟨y, hyS, hyx, hty⟩; exact hty.trans_le (hψ hyS hp hyx)
  rw [setIntegral_congr_set hae]
  have hcompl : (Prod.fst ⁻¹' V : Set (ℝ × Y))ᶜ = Prod.fst ⁻¹' Vᶜ := by ext p; simp
  have h1 := integral_add_compl (measurable_fst hVm) hg
  rw [hcompl, hg0] at h1
  have h2 := aux_gen_fosd_lowerSet_nonpos hg hg0 hlow hVup.compl
  linarith

end FOSD

section Layer

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℝ}

-- (Internal helper, not a book item.)
lemma aux_gen_set_identity (hg : Integrable g ν) {T : Set α} (hT : MeasurableSet T) :
    ν.withDensity (fun p => ENNReal.ofReal (g p)) T ≠ ⊤ ∧
    ν.withDensity (fun p => ENNReal.ofReal (-g p)) T ≠ ⊤ ∧
    ∫ p in T, g p ∂ν = (ν.withDensity (fun p => ENNReal.ofReal (g p)) T).toReal -
      (ν.withDensity (fun p => ENNReal.ofReal (-g p)) T).toReal := by
  rw [withDensity_apply _ hT, withDensity_apply _ hT]
  exact ⟨(hg.restrict.lintegral_lt_top).ne, (hg.neg.restrict.lintegral_lt_top).ne,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg.restrict⟩

-- (Internal helper, not a book item.)
lemma aux_gen_setOf_ae_eq {f₁ f₂ : α → ℝ} (P : ℝ → Prop) (he : f₁ =ᵐ[ν] f₂) :
    {p | P (f₁ p)} =ᵐ[ν] {p | P (f₂ p)} := by
  filter_upwards [he] with p hp
  change P (f₁ p) = P (f₂ p)
  rw [hp]

-- (Internal helper, not a book item.)
lemma aux_gen_layer_identity (hg : Integrable g ν) {h : α → ℝ} (hh : Measurable h)
    (hh0 : 0 ≤ᵐ[ν] h) (hhg : Integrable (fun p => h p * g p) ν) :
    (∫⁻ t in Ioi 0, ν.withDensity (fun p => ENNReal.ofReal (g p)) {p | t < h p}) ≠ ⊤ ∧
    (∫⁻ t in Ioi 0, ν.withDensity (fun p => ENNReal.ofReal (-g p)) {p | t < h p}) ≠ ⊤ ∧
    ∫ p, h p * g p ∂ν =
      (∫⁻ t in Ioi 0, ν.withDensity (fun p => ENNReal.ofReal (g p)) {p | t < h p}).toReal -
      (∫⁻ t in Ioi 0, ν.withDensity (fun p => ENNReal.ofReal (-g p)) {p | t < h p}).toReal := by
  have hlc : ∀ μ : Measure α, μ ≪ ν → ∫⁻ p, ENNReal.ofReal (h p) ∂μ =
      ∫⁻ t in Ioi 0, μ {p | t < h p} := fun μ hμ =>
    lintegral_eq_lintegral_meas_lt μ (hμ.ae_le hh0) hh.aemeasurable
  have hconv : ∀ (s : ℝ), ∫⁻ p, ENNReal.ofReal (h p) ∂(ν.withDensity
      (fun p => ENNReal.ofReal (s * g p))) = ∫⁻ p, ENNReal.ofReal (s * (h p * g p)) ∂ν := by
    intro s
    have hd : AEMeasurable (fun p => ENNReal.ofReal (s * g p)) ν :=
      (hg.aemeasurable.const_mul s).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul₀ hd hh.aemeasurable.ennreal_ofReal]
    apply lintegral_congr_ae
    filter_upwards [hh0] with p hp
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul' hp]
    congr 1; ring
  have hp' := hconv 1
  have hm' := hconv (-1)
  simp only [one_mul, neg_one_mul] at hp' hm'
  rw [hlc _ (withDensity_absolutelyContinuous _ _)] at hp' hm'
  refine ⟨?_, ?_, ?_⟩
  · rw [hp']; exact hhg.lintegral_lt_top.ne
  · rw [hm']; exact hhg.neg.lintegral_lt_top.ne
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hhg, hp', hm']

end Layer

section Strict

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure (ℝ × Y)} {g : ℝ × Y → ℝ}

-- (Internal helper, not a book item.)
lemma aux_gen_fosd_kernel_strict (hg : Integrable g ν) (hg0 : ∫ p, g p ∂ν = 0)
    (hlow : ∀ t, ∫ p in Prod.fst ⁻¹' Iic t, g p ∂ν ≤ 0) {S : Set ℝ} (hS : ∀ᵐ p ∂ν, p.1 ∈ S)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁m : AEMeasurable (fun p => ψ₁ p.1) ν)
    (hψ₂m : AEMeasurable (fun p => ψ₂ p.1) ν) (hψ₂ : MonotoneOn ψ₂ S)
    (hcomon : ∀ x ∈ S, ∀ y ∈ S, ψ₂ x ≤ ψ₂ y → ψ₁ x ≤ ψ₁ y)
    (hψ₁0 : ∀ x ∈ S, 0 ≤ ψ₁ x) (hψ₂0 : ∀ x ∈ S, 0 ≤ ψ₂ x)
    (hψ₁g : Integrable (fun p => ψ₁ p.1 * g p) ν) (hψ₂g : Integrable (fun p => ψ₂ p.1 * g p) ν)
    (h1 : 0 < ∫ p, ψ₁ p.1 * g p ∂ν) :
    0 < ∫ p, ψ₂ p.1 * g p ∂ν := by
  set νp := ν.withDensity (fun p => ENNReal.ofReal (g p)) with hνp
  set νm := ν.withDensity (fun p => ENNReal.ofReal (-g p)) with hνm
  set h₁ := hψ₁m.mk _ with hh₁def
  set h₂ := hψ₂m.mk _ with hh₂def
  have hh₁ : Measurable h₁ := hψ₁m.measurable_mk
  have hh₂ : Measurable h₂ := hψ₂m.measurable_mk
  have he₁ : (fun p => ψ₁ p.1) =ᵐ[ν] h₁ := hψ₁m.ae_eq_mk
  have he₂ : (fun p => ψ₂ p.1) =ᵐ[ν] h₂ := hψ₂m.ae_eq_mk
  have hge₁ : (fun p => ψ₁ p.1 * g p) =ᵐ[ν] fun p => h₁ p * g p := by
    filter_upwards [he₁] with p hp; rw [hp]
  have hge₂ : (fun p => ψ₂ p.1 * g p) =ᵐ[ν] fun p => h₂ p * g p := by
    filter_upwards [he₂] with p hp; rw [hp]
  have hh₁0 : 0 ≤ᵐ[ν] h₁ := by
    filter_upwards [he₁, hS] with p hp hpS; rw [← hp]; exact hψ₁0 _ hpS
  have hh₂0 : 0 ≤ᵐ[ν] h₂ := by
    filter_upwards [he₂, hS] with p hp hpS; rw [← hp]; exact hψ₂0 _ hpS
  rw [integral_congr_ae hge₁] at h1
  rw [integral_congr_ae hge₂]
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, 0 < ∫ p in {p : ℝ × Y | u₀ < ψ₁ p.1}, g p ∂ν := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hfp, hfm, hid⟩ := aux_gen_layer_identity hg hh₁ hh₁0 (hψ₁g.congr hge₁)
    have hle : ∀ t, νp {p | t < h₁ p} ≤ νm {p | t < h₁ p} := by
      intro t
      obtain ⟨hp, hm, hT⟩ := aux_gen_set_identity hg
        (measurableSet_lt measurable_const hh₁ : MeasurableSet {p : ℝ × Y | t < h₁ p})
      have hset : {p : ℝ × Y | t < h₁ p} =ᵐ[ν] {p : ℝ × Y | t < ψ₁ p.1} :=
        aux_gen_setOf_ae_eq (fun x => t < x) he₁.symm
      have := hcon t
      rw [← setIntegral_congr_set hset, hT] at this
      exact (ENNReal.toReal_le_toReal hp hm).mp (by linarith)
    have hmono : (∫⁻ t in Ioi 0, νp {p | t < h₁ p}) ≤ ∫⁻ t in Ioi 0, νm {p | t < h₁ p} :=
      lintegral_mono fun t => hle t
    have := ENNReal.toReal_mono hfm hmono
    linarith
  set W : Set ℝ := {w | ∃ x ∈ S, u₀ < ψ₁ x ∧ ψ₂ x ≤ w} with hW
  have hWup : IsUpperSet W := fun w w' hww' ⟨x, hxS, hx1, hx2⟩ => ⟨x, hxS, hx1, hx2.trans hww'⟩
  have hae : {p : ℝ × Y | u₀ < ψ₁ p.1} =ᵐ[ν] {p : ℝ × Y | ψ₂ p.1 ∈ W} := by
    filter_upwards [hS] with p hp
    apply propext; constructor
    · intro h; exact ⟨p.1, hp, h, le_rfl⟩
    · rintro ⟨x, hxS, hx1, hx2⟩; exact hx1.trans_le (hcomon x hxS p.1 hp hx2)
  have hWpos : 0 < ∫ p in {p : ℝ × Y | ψ₂ p.1 ∈ W}, g p ∂ν := by
    rwa [← setIntegral_congr_set hae]
  have hfull : ∀ T : Set (ℝ × Y), (∀ p : ℝ × Y, p.1 ∈ S → p ∈ T) → ∫ p in T, g p ∂ν = 0 := by
    intro T hT
    have : T =ᵐ[ν] (univ : Set (ℝ × Y)) := by
      filter_upwards [hS] with p hp
      exact propext ⟨fun _ => mem_univ p, fun _ => hT p hp⟩
    rw [setIntegral_congr_set this, setIntegral_univ, hg0]
  have hWne : W.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h] at hWpos; simp at hWpos
  have hWbdd : BddBelow W := by
    by_contra h
    have hWuniv : W = univ := eq_univ_of_forall fun y => by
      obtain ⟨x, hx, hxy⟩ := not_bddBelow_iff.mp h y
      exact hWup hxy.le hx
    have := hfull {p : ℝ × Y | ψ₂ p.1 ∈ W} (fun p _ => by rw [hWuniv]; trivial)
    linarith
  have hIoi : Ioi (sInf W) ⊆ W := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt hWne hy
    exact hWup hxy.le hx
  have hIci : W ⊆ Ici (sInf W) := fun x hx => csInf_le hWbdd hx
  set c := sInf W with hc
  have hlvl_m : ∀ t, MeasurableSet {p : ℝ × Y | t < h₂ p} := fun t =>
    measurableSet_lt measurable_const hh₂
  have hset₂ : ∀ t, {p : ℝ × Y | t < h₂ p} =ᵐ[ν] {p : ℝ × Y | t < ψ₂ p.1} := fun t =>
    aux_gen_setOf_ae_eq (fun x => t < x) he₂.symm
  have hlevel : ∀ t, νm {p | t < h₂ p} ≤ νp {p | t < h₂ p} := by
    intro t
    obtain ⟨hp, hm, hT⟩ := aux_gen_set_identity hg (hlvl_m t)
    have := aux_gen_fosd_upperLevel_nonneg_on hg hg0 hlow hS hψ₂ t
    rw [← setIntegral_congr_set (hset₂ t), hT] at this
    exact (ENNReal.toReal_le_toReal hm hp).mp (by linarith)
  obtain ⟨J, hJm, hJsub, hJpos, hJlt⟩ : ∃ J : Set ℝ, MeasurableSet J ∧ J ⊆ Ioi 0 ∧
      volume J ≠ 0 ∧ ∀ t ∈ J, νm {p | t < h₂ p} < νp {p | t < h₂ p} := by
    by_cases hcW : c ∈ W
    · have hWeq : W = Ici c := subset_antisymm hIci fun y hy => by
        rcases eq_or_lt_of_le (show c ≤ y from hy) with h | h
        · rw [← h]; exact hcW
        · exact hIoi h
      set T₀ : Set (ℝ × Y) := {p | c ≤ h₂ p} with hT₀
      have hT₀m : MeasurableSet T₀ := measurableSet_le measurable_const hh₂
      have hT₀set : {p : ℝ × Y | h₂ p ∈ W} = T₀ := by
        ext p; simp only [mem_setOf_eq, hT₀, hWeq, mem_Ici]
      have hT₀eq : {p : ℝ × Y | ψ₂ p.1 ∈ W} =ᵐ[ν] T₀ := by
        rw [← hT₀set]; exact aux_gen_setOf_ae_eq (fun x => x ∈ W) he₂
      have hcpos : 0 < c := by
        by_contra hneg; push Not at hneg
        have := hfull {p : ℝ × Y | ψ₂ p.1 ∈ W} (fun p hp => by
          rw [hWeq]; exact hneg.trans (hψ₂0 _ hp))
        linarith
      obtain ⟨hp0, hm0, hT0id⟩ := aux_gen_set_identity hg hT₀m
      have hlt0 : νm T₀ < νp T₀ := by
        rw [setIntegral_congr_set hT₀eq, hT0id] at hWpos
        exact (ENNReal.toReal_lt_toReal hm0 hp0).mp (by linarith)
      set Tn : ℕ → Set (ℝ × Y) := fun n => {p | c - 1 / ((n : ℝ) + 1) < h₂ p} with hTn
      have hTn_anti : Antitone Tn := by
        intro m n hmn p hp
        simp only [hTn, mem_setOf_eq] at hp ⊢
        have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
      have hTn_inter : ⋂ n, Tn n = T₀ := by
        ext p
        simp only [hTn, hT₀, mem_iInter, mem_setOf_eq]
        constructor
        · intro h
          by_contra hlt; push Not at hlt
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          have := h n
          linarith
        · intro h n
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      have hlim := tendsto_measure_iInter_atTop (μ := νm)
        (fun n => (measurableSet_lt measurable_const hh₂).nullMeasurableSet) hTn_anti
        ⟨0, (aux_gen_set_identity hg (measurableSet_lt measurable_const hh₂ :
          MeasurableSet (Tn 0))).2.1⟩
      rw [hTn_inter] at hlim
      have hev1 : ∀ᶠ n in atTop, νm (Tn n) < νp T₀ := (tendsto_order.1 hlim).2 _ hlt0
      have hev2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < c :=
        (tendsto_order.1 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 _ hcpos
      obtain ⟨N, hN1, hN2⟩ := (hev1.and hev2).exists
      refine ⟨Ico (c - 1 / ((N : ℝ) + 1)) c, measurableSet_Ico, fun t ht => ?_, ?_, ?_⟩
      · exact lt_of_lt_of_le (by linarith) ht.1
      · rw [Real.volume_Ico]
        have : (0:ℝ) < 1 / ((N : ℝ) + 1) := by positivity
        exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
      · intro t ht
        have hs1 : T₀ ⊆ {p : ℝ × Y | t < h₂ p} := fun p hp => lt_of_lt_of_le ht.2 hp
        have hs2 : {p : ℝ × Y | t < h₂ p} ⊆ Tn N := fun p hp => lt_of_le_of_lt ht.1 hp
        exact (measure_mono hs2).trans_lt (hN1.trans_le (measure_mono hs1))
    · have hWeq : W = Ioi c := by
        refine subset_antisymm (fun x hx => ?_) hIoi
        have h1 : c ≤ x := hIci hx
        have h2 : c ≠ x := fun h => hcW (by rw [h]; exact hx)
        exact lt_of_le_of_ne h1 h2
      set T₀ : Set (ℝ × Y) := {p | c < h₂ p} with hT₀
      have hT₀set : {p : ℝ × Y | h₂ p ∈ W} = T₀ := by
        ext p; simp only [mem_setOf_eq, hT₀, hWeq, mem_Ioi]
      have hT₀eq : {p : ℝ × Y | ψ₂ p.1 ∈ W} =ᵐ[ν] T₀ := by
        rw [← hT₀set]; exact aux_gen_setOf_ae_eq (fun x => x ∈ W) he₂
      have hcnn : 0 ≤ c := by
        by_contra hneg; push Not at hneg
        have := hfull {p : ℝ × Y | ψ₂ p.1 ∈ W} (fun p hp => by
          rw [hWeq]; exact lt_of_lt_of_le hneg (hψ₂0 _ hp))
        linarith
      obtain ⟨hp0, hm0, hT0id⟩ := aux_gen_set_identity hg (hlvl_m c)
      have hlt0 : νm T₀ < νp T₀ := by
        rw [setIntegral_congr_set hT₀eq, hT0id] at hWpos
        exact (ENNReal.toReal_lt_toReal hm0 hp0).mp (by linarith)
      set Tn : ℕ → Set (ℝ × Y) := fun n => {p | c + 1 / ((n : ℝ) + 1) < h₂ p} with hTn
      have hTn_mono : Monotone Tn := by
        intro m n hmn p hp
        simp only [hTn, mem_setOf_eq] at hp ⊢
        have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
      have hTn_union : ⋃ n, Tn n = T₀ := by
        ext p
        simp only [hTn, hT₀, mem_iUnion, mem_setOf_eq]
        constructor
        · rintro ⟨n, hn⟩
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        · intro h
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
          exact ⟨n, by linarith⟩
      have hlim := tendsto_measure_iUnion_atTop (μ := νp) hTn_mono
      rw [hTn_union] at hlim
      have hev1 : ∀ᶠ n in atTop, νm T₀ < νp (Tn n) := (tendsto_order.1 hlim).1 _ hlt0
      obtain ⟨N, hN1⟩ := hev1.exists
      refine ⟨Ioc c (c + 1 / ((N : ℝ) + 1)), measurableSet_Ioc, fun t ht => ?_, ?_, ?_⟩
      · exact lt_of_le_of_lt hcnn ht.1
      · rw [Real.volume_Ioc]
        have : (0:ℝ) < 1 / ((N : ℝ) + 1) := by positivity
        exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
      · intro t ht
        have hs1 : Tn N ⊆ {p : ℝ × Y | t < h₂ p} := fun p hp => lt_of_le_of_lt ht.2 hp
        have hs2 : {p : ℝ × Y | t < h₂ p} ⊆ T₀ := fun p hp => lt_trans ht.1 hp
        exact (measure_mono hs2).trans_lt (hN1.trans_le (measure_mono hs1))
  obtain ⟨hfp, hfm, hid⟩ := aux_gen_layer_identity hg hh₂ hh₂0 (hψ₂g.congr hge₂)
  rw [hid, sub_pos]
  have hmeasF : ∀ μ : Measure (ℝ × Y), Measurable (fun t : ℝ => μ {p | t < h₂ p}) := fun μ =>
    Antitone.measurable (fun t t' htt' => measure_mono fun p hp => lt_of_le_of_lt htt' hp)
  have hstrict := lintegral_strict_mono_of_ae_le_of_ae_lt_on (μ := volume.restrict (Ioi 0))
    (hmeasF νp).aemeasurable hfm (Eventually.of_forall hlevel) (s := J)
    (by rw [Measure.restrict_apply hJm, inter_eq_self_of_subset_left hJsub]; exact hJpos)
    (Eventually.of_forall fun t ht => hJlt t ht)
  exact ENNReal.toReal_strict_mono hfp hstrict

end Strict

-- (Internal helper, not a book item.)
lemma aux_gen_slope_rate {φ : ℝ → ℝ} {A : Set ℝ} {a D : ℝ} (hA : A ∈ 𝓝 a)
    (hd : HasDerivWithinAt φ D A a) (hD : 0 < D) :
    ∃ r > 0, ∀ b, a < b → b < a + r → φ a + D / 2 * (b - a) ≤ φ b := by
  have h1 := (hd.hasDerivAt hA)
  rw [hasDerivAt_iff_isLittleO] at h1
  have h2 := h1.def (c := D / 2) (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h2
  refine ⟨r, hr, fun b hab hbr => ?_⟩
  have hdist : dist b a < r := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have := hball hdist
  simp only [Real.norm_eq_abs, smul_eq_mul] at this
  rw [abs_of_pos (by linarith : (0:ℝ) < b - a)] at this
  have h3 := (abs_le.mp this).1
  nlinarith

-- (Internal helper, not a book item.)
lemma aux_gen_hasDerivAt_zero_of_sq {φ : ℝ → ℝ} {a K : ℝ}
    (h : ∀ᶠ b in 𝓝 a, |φ b - φ a| ≤ K * (b - a) ^ 2) : HasDerivAt φ 0 a := by
  have h1 : (fun b => φ b - φ a) =O[𝓝 a] fun b => ‖b - a‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [h] with b hb
    simpa [Real.norm_eq_abs, sq_abs] using hb
  have h2 := h1.hasFDerivAt (𝕜 := ℝ) (by norm_num : 1 < 2)
  have h3 : HasDerivAt (fun b => φ b - φ a) 0 a := by simpa using h2.hasDerivAt
  simpa using h3.add_const (φ a)

-- (Internal helper, not a book item.)
lemma aux_gen_tangent_le {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ univ φ) (hd : Differentiable ℝ φ)
    (x y : ℝ) : φ y ≤ φ x + deriv φ x * (y - x) := by
  rcases lt_trichotomy x y with h | rfl | h
  · have h1 := hφ.slope_le_of_hasDerivAt (mem_univ x) (mem_univ y) h (hd x).hasDerivAt
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith
  · simp
  · have h1 := hφ.le_slope_of_hasDerivAt (mem_univ y) (mem_univ x) h (hd x).hasDerivAt
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    nlinarith

-- (Internal helper, not a book item.)
lemma aux_gen_le_of_borch {G U : ℝ → ℝ} (hG : ConcaveOn ℝ univ G) (hGd : Differentiable ℝ G)
    (hU : ConcaveOn ℝ univ U) (hUd : Differentiable ℝ U) {α x s t : ℝ} (hα : 0 ≤ α)
    (hB : deriv G (x - s) = α * deriv U s) :
    G (x - t) ≤ G (x - s) + α * (U s - U t) := by
  have h1 := aux_gen_tangent_le hG hGd (x - s) (x - t)
  have h2 := mul_le_mul_of_nonneg_left (aux_gen_tangent_le hU hUd s t) hα
  rw [hB] at h1
  have e1 : α * deriv U s * (x - t - (x - s)) = α * (deriv U s * (s - t)) := by ring
  have e2 : α * (U s + deriv U s * (t - s)) = α * U s - α * (deriv U s * (s - t)) := by ring
  rw [e1] at h1
  rw [e2] at h2
  nlinarith

-- (Internal helper, not a book item.)
lemma aux_gen_exists_max_on_Icc {W : ℝ → ℝ} {A : Set ℝ} {a ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (hsub : Icc (a - ϱ) (a + ϱ) ⊆ A) (hcont : ∀ b ∈ A, ContinuousWithinAt W A b) :
    ∃ a'' ∈ Icc (a - ϱ) (a + ϱ), IsMaxOn W (Icc (a - ϱ) (a + ϱ)) a'' :=
  isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith))
    (fun b hb => (hcont b (hsub hb)).mono hsub)

-- (Internal helper, not a book item.)
lemma aux_gen_expansion {G U : ℝ → ℝ} (hGd : Differentiable ℝ G) (hUd : Differentiable ℝ U)
    (hG' : Continuous (deriv G)) (hU' : Continuous (deriv U)) (lo hi K : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ x z z' m : ℝ, |x| ≤ K → z ∈ Icc lo hi → |z' - z| ≤ δ → |m| ≤ K →
      m * deriv U z = deriv G (x - z) →
      |G (x - z') - G (x - z) + m * (U z' - U z)| ≤ ε * |z' - z| := by
  set IG : Set ℝ := Icc (-K - hi - 1) (K - lo + 1) with hIG
  set IU : Set ℝ := Icc (lo - 1) (hi + 1) with hIU
  have hucG :=
    (isCompact_Icc (a := -K - hi - 1) (b := K - lo + 1)).uniformContinuousOn_of_continuous
      hG'.continuousOn
  have hucU := (isCompact_Icc (a := lo - 1) (b := hi + 1)).uniformContinuousOn_of_continuous
    hU'.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hucG hucU
  obtain ⟨δG, hδG, hG⟩ := hucG (ε / 2) (by linarith)
  obtain ⟨δU, hδU, hU⟩ := hucU (ε / (2 * (|K| + 1))) (by positivity)
  refine ⟨min (min δG δU) 1 / 2, by positivity, ?_⟩
  intro x z z' m hx hz hzz' hm hmz
  have hδ1 : min (min δG δU) 1 / 2 < δG := by
    have := min_le_left (min δG δU) 1; have := min_le_left δG δU; linarith
  have hδ2 : min (min δG δU) 1 / 2 < δU := by
    have := min_le_left (min δG δU) 1; have := min_le_right δG δU; linarith
  have hδ3 : min (min δG δU) 1 / 2 < 1 := by
    have := min_le_right (min δG δU) 1; linarith
  have hK0 : 0 ≤ K := (abs_nonneg m).trans hm
  have hxa := abs_le.mp hx
  set F : ℝ → ℝ := fun w => G (x - w) + m * U w with hF
  have hFd : ∀ w, HasDerivAt F (-deriv G (x - w) + m * deriv U w) w := by
    intro w
    have h1 : HasDerivAt (fun w => x - w) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub x
    have h2 : HasDerivAt (fun w => G (x - w)) (deriv G (x - w) * (-1)) w :=
      (hGd (x - w)).hasDerivAt.comp w h1
    have h3 : HasDerivAt (fun w => m * U w) (m * deriv U w) w :=
      (hUd w).hasDerivAt.const_mul m
    exact (h2.fun_add h3).congr_deriv (by ring)
  have hbound : ∀ w ∈ uIcc z z', ‖-deriv G (x - w) + m * deriv U w‖ ≤ ε := by
    intro w hw
    have hwz : |w - z| ≤ |z' - z| := by
      rcases le_total z z' with h | h
      · rw [uIcc_of_le h] at hw
        rw [abs_of_nonneg (by linarith [hw.1]), abs_of_nonneg (by linarith)]; linarith [hw.2]
      · rw [uIcc_of_ge h] at hw
        rw [abs_of_nonpos (by linarith [hw.2]), abs_of_nonpos (by linarith)]; linarith [hw.1]
    have hwz' : |w - z| < 1 := by linarith
    have hwa := abs_lt.mp hwz'
    have hzI : z ∈ IU := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hwI : w ∈ IU := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hxz : x - z ∈ IG := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hxw : x - w ∈ IG := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have e1 : dist (x - w) (x - z) < δG := by
      rw [Real.dist_eq, show x - w - (x - z) = -(w - z) by ring, abs_neg]; linarith
    have e2 : dist w z < δU := by rw [Real.dist_eq]; linarith
    have hGb := hG (x - w) hxw (x - z) hxz e1
    have hUb := hU w hwI z hzI e2
    rw [Real.dist_eq] at hGb hUb
    have e3 : -deriv G (x - w) + m * deriv U w =
        -(deriv G (x - w) - deriv G (x - z)) + m * (deriv U w - deriv U z) := by
      rw [← hmz]; ring
    rw [Real.norm_eq_abs, e3]
    calc |-(deriv G (x - w) - deriv G (x - z)) + m * (deriv U w - deriv U z)|
        ≤ |deriv G (x - w) - deriv G (x - z)| + |m| * |deriv U w - deriv U z| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul]
      _ ≤ ε / 2 + K * (ε / (2 * (|K| + 1))) := by
          gcongr
      _ ≤ ε := by
          rw [abs_of_nonneg hK0]
          have : K * (ε / (2 * (K + 1))) ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          linarith
  have hmvt := (convex_uIcc z z').norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (hFd w).hasDerivWithinAt) hbound left_mem_uIcc right_mem_uIcc
  simp only [hF, Real.norm_eq_abs] at hmvt
  have e4 : G (x - z') + m * U z' - (G (x - z) + m * U z) =
      G (x - z') - G (x - z) + m * (U z' - U z) := by ring
  rw [e4] at hmvt
  exact hmvt

-- (Internal helper, not a book item.)
lemma aux_gen_le_of_dense {A D O : Set ℝ} (hD : A ⊆ closure D) (hDA : D ⊆ A) (hO : IsOpen O)
    {φ ψ : ℝ → ℝ} (hφ : ContinuousOn φ A) (hψ : ContinuousOn ψ A)
    (h : ∀ b ∈ D ∩ O, φ b ≤ ψ b) : ∀ b ∈ A ∩ O, φ b ≤ ψ b := by
  rintro b ⟨hbA, hbO⟩
  have hb : b ∈ closure (O ∩ D) := hO.inter_closure ⟨hbO, hD hbA⟩
  exact ContinuousWithinAt.closure_le hb ((hφ b hbA).mono fun z hz => hDA hz.2)
    ((hψ b hbA).mono fun z hz => hDA hz.2) fun z hz => h z ⟨hz.2, hz.1⟩

section Lin

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

-- (Internal helper, not a book item.)
lemma aux_gen_ker_le (ℓ₁ ℓ₂ : E →ₗ[ℝ] ℝ) (h : LinearMap.ker ℓ₂ ≤ LinearMap.ker ℓ₁) :
    ∃ c : ℝ, ℓ₁ = c • ℓ₂ := by
  have h' : ⨅ _ : Unit, LinearMap.ker ℓ₂ ≤ LinearMap.ker ℓ₁ := by simpa using h
  have hmem := mem_span_of_iInf_ker_le_ker (L := fun _ : Unit => ℓ₂) (K := ℓ₁) h'
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, hc.symm⟩

-- (Internal helper, not a book item.)
lemma aux_gen_span_two (l₁ l₂ l₃ : E →ₗ[ℝ] ℝ)
    (h : LinearMap.ker l₁ ⊓ LinearMap.ker l₂ ≤ LinearMap.ker l₃) :
    ∃ α β : ℝ, α • l₁ + β • l₂ = l₃ := by
  have h' : ⨅ i, LinearMap.ker (![l₁, l₂] i) ≤ LinearMap.ker l₃ := by
    intro v hv
    simp only [Submodule.mem_iInf, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hv
    exact h ⟨hv.1, hv.2⟩
  have hs := mem_span_of_iInf_ker_le_ker h'
  rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at hs
  exact hs

-- (Internal helper, not a book item.)
lemma aux_gen_witness (l₁ l₂ l₃ : E →ₗ[ℝ] ℝ)
    (h : ¬ LinearMap.ker l₁ ⊓ LinearMap.ker l₂ ≤ LinearMap.ker l₃) :
    ∃ v, l₁ v = 0 ∧ l₂ v = 0 ∧ l₃ v = -1 := by
  obtain ⟨v, hv, hv3⟩ := SetLike.not_le_iff_exists.mp h
  have h3 : l₃ v ≠ 0 := hv3
  refine ⟨(-(l₃ v)⁻¹) • v, ?_, ?_, ?_⟩
  · simp [(LinearMap.mem_ker.mp hv.1)]
  · simp [(LinearMap.mem_ker.mp hv.2)]
  · simp [h3]

end Lin

section Carrier

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) (E : ℕ → Set α)

-- (Internal helper, not a book item.)
def auxGenTest (hE : Monotone E) : Submodule ℝ (α → ℝ) where
  carrier := {η | AEStronglyMeasurable η μ ∧ (∃ C, ∀ᵐ p ∂μ, ‖η p‖ ≤ C) ∧
    ∃ n, ∀ᵐ p ∂μ, p ∉ E n → η p = 0}
  zero_mem' := ⟨aestronglyMeasurable_const, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro η ζ ⟨hη, ⟨C, hC⟩, ⟨n, hn⟩⟩ ⟨hζ, ⟨D, hD⟩, ⟨k, hk⟩⟩
    refine ⟨hη.add hζ, ⟨C + D, ?_⟩, ⟨max n k, ?_⟩⟩
    · filter_upwards [hC, hD] with p h1 h2
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · filter_upwards [hn, hk] with p h1 h2 hp
      have hpn : p ∉ E n := fun h => hp (hE (le_max_left n k) h)
      have hpk : p ∉ E k := fun h => hp (hE (le_max_right n k) h)
      simp [h1 hpn, h2 hpk]
  smul_mem' := by
    rintro c η ⟨hη, ⟨C, hC⟩, ⟨n, hn⟩⟩
    refine ⟨hη.const_smul c, ⟨‖c‖ * C, ?_⟩, ⟨n, ?_⟩⟩
    · filter_upwards [hC] with p h1
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
    · filter_upwards [hn] with p h1 hp
      simp [h1 hp]

variable {μ E}

-- (Internal helper, not a book item.)
lemma aux_gen_integrable_mul_of_mem {hE : Monotone E} {w : α → ℝ}
    (hw : ∀ n, IntegrableOn w (E n) μ) {η : α → ℝ} (hη : η ∈ auxGenTest μ E hE) :
    Integrable (fun p => η p * w p) μ := by
  obtain ⟨hm, ⟨C, hC⟩, ⟨n, hn⟩⟩ := hη
  have h1 : IntegrableOn (fun p => η p * w p) (E n) μ :=
    (hw n).bdd_mul hm.restrict (ae_restrict_of_ae hC)
  refine h1.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [hn] with p hp hpE
  simp [hp hpE]

-- (Internal helper, not a book item.)
noncomputable def auxGenEll (hE : Monotone E) (w : α → ℝ) (hw : ∀ n, IntegrableOn w (E n) μ) :
    auxGenTest μ E hE →ₗ[ℝ] ℝ where
  toFun η := ∫ p, (η : α → ℝ) p * w p ∂μ
  map_add' η ζ := by
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (aux_gen_integrable_mul_of_mem hw η.2)
      (aux_gen_integrable_mul_of_mem hw ζ.2)
  map_smul' c η := by
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact integral_const_mul c _

-- (Internal helper, not a book item.)
lemma aux_gen_indicator_mem {hE : Monotone E} (n : ℕ) (hEn : NullMeasurableSet (E n) μ)
    {B : Set α} (hB : MeasurableSet B) :
    (B ∩ E n).indicator (fun _ => (1 : ℝ)) ∈ auxGenTest μ E hE := by
  refine ⟨aestronglyMeasurable_const.indicator₀ (hB.nullMeasurableSet.inter hEn), ⟨1, ?_⟩,
    ⟨n, ?_⟩⟩
  · filter_upwards with p
    by_cases h : p ∈ B ∩ E n <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
  · filter_upwards with p hp
    exact Set.indicator_of_notMem (fun h => hp h.2) _

-- (Internal helper, not a book item.)
lemma aux_gen_ae_eq_zero_of_ell {hE : Monotone E} (hEm : ∀ n, NullMeasurableSet (E n) μ)
    (hcov : ∀ᵐ p ∂μ, ∃ n, p ∈ E n) {w : α → ℝ} (hw : ∀ n, IntegrableOn w (E n) μ)
    (h0 : ∀ η ∈ auxGenTest μ E hE, ∫ p, η p * w p ∂μ = 0) : w =ᵐ[μ] 0 := by
  have hn : ∀ n, w =ᵐ[μ.restrict (E n)] 0 := by
    intro n
    refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero (μ := μ.restrict (E n)) (hw n)
      (fun B hB _ => ?_)
    have e : (fun p => (B ∩ E n).indicator (fun _ => (1 : ℝ)) p * w p) =
        (B ∩ E n).indicator w := by
      funext p
      by_cases hp : p ∈ B ∩ E n <;> simp [hp]
    rw [Measure.restrict_restrict hB, ← integral_indicator₀ (hB.nullMeasurableSet.inter (hEm n)),
      ← e]
    exact h0 _ (aux_gen_indicator_mem n (hEm n) hB)
  have hn' : ∀ n, ∀ᵐ p ∂μ, p ∈ E n → w p = 0 := fun n =>
    (ae_restrict_iff'₀ (hEm n)).mp (hn n)
  rw [← ae_all_iff] at hn'
  filter_upwards [hn', hcov] with p hp hpc
  obtain ⟨n, hpn⟩ := hpc
  exact hp n hpn

end Carrier

end Papers.Holmstrom1979

namespace Papers.Holmstrom1979

section Law

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {F : α → ℝ}

-- (Internal helper, not a book item.)
lemma aux_gen_law_isProb (hF : Integrable F ν) (hF0 : 0 ≤ᵐ[ν] F) (h1 : ∫ p, F p ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity fun p => ENNReal.ofReal (F p)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hF hF0, h1, ENNReal.ofReal_one]

-- (Internal helper, not a book item.)
lemma aux_gen_law_integral (hF : Integrable F ν) (hF0 : 0 ≤ᵐ[ν] F) (k : α → ℝ) :
    ∫ p, k p ∂(ν.withDensity fun p => ENNReal.ofReal (F p)) = ∫ p, F p * k p ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hF.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hF0] with p hp
  simp [ENNReal.toReal_ofReal hp, smul_eq_mul]

-- (Internal helper, not a book item.)
lemma aux_gen_law_integrable_iff (hF : Integrable F ν) (hF0 : 0 ≤ᵐ[ν] F) (k : α → ℝ) :
    Integrable k (ν.withDensity fun p => ENNReal.ofReal (F p)) ↔
      Integrable (fun p => F p * k p) ν := by
  rw [integrable_withDensity_iff_integrable_smul₀' hF.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [hF0] with p hp
  simp [ENNReal.toReal_ofReal hp, smul_eq_mul]

-- (Internal helper, not a book item.)
lemma aux_gen_law_ac_right (hF : Integrable F ν) (hpos : ∀ᵐ p ∂ν, 0 < F p) :
    ν ≪ ν.withDensity fun p => ENNReal.ofReal (F p) :=
  withDensity_absolutelyContinuous' hF.aemeasurable.ennreal_ofReal
    (by filter_upwards [hpos] with p hp; exact (ENNReal.ofReal_pos.2 hp).ne')

end Law

-- (Internal helper, not a book item.)
lemma aux_gen_condExp_jensen {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) {B : Set Ω} (hB : MeasurableSet[m] B)
    {X : Ω → ℝ} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ univ φ) (hφc : Continuous φ)
    (hXB : Integrable (B.indicator X) P) (hφXB : Integrable (B.indicator fun ω => φ (X ω)) P) :
    ∀ᵐ ω ∂P, ω ∈ B → P[B.indicator (fun ω => φ (X ω)) | m] ω ≤ φ (P[B.indicator X | m] ω) := by
  have hBm : MeasurableSet[mΩ] B := hm _ hB
  have hBcm : MeasurableSet[m] Bᶜ := hB.compl
  have hsplit : (fun ω => φ (B.indicator X ω)) =
      B.indicator (fun ω => φ (X ω)) + Bᶜ.indicator (fun _ => φ 0) := by
    ext ω
    by_cases h : ω ∈ B <;> simp [h, Set.indicator]
  have hi2 : Integrable (Bᶜ.indicator (fun _ : Ω => φ 0)) P :=
    (integrable_const (φ 0)).indicator hBm.compl
  have hφ1B : Integrable (fun ω => φ (B.indicator X ω)) P := by rw [hsplit]; exact hφXB.add hi2
  have hJ := hφ.condExp_map_le_univ hm hφc.upperSemicontinuous hXB hφ1B
  have hce : P[fun ω => φ (B.indicator X ω) | m] =ᵐ[P]
      P[B.indicator (fun ω => φ (X ω)) | m] + Bᶜ.indicator (fun _ => φ 0) := by
    rw [hsplit]
    refine (condExp_add hφXB hi2 m).trans ?_
    refine Filter.EventuallyEq.add (Filter.EventuallyEq.refl _ _) ?_
    refine (condExp_indicator (integrable_const (φ 0)) hBcm).trans ?_
    rw [condExp_const hm]
  filter_upwards [hJ, hce] with ω h1 h2 hω
  have : P[fun ω => φ (B.indicator X ω) | m] ω = P[B.indicator (fun ω => φ (X ω)) | m] ω := by
    rw [h2]; simp [hω, Set.indicator]
  rw [← this]
  exact h1

-- (Internal helper, not a book item.)
lemma aux_gen_aestronglyMeasurable_of_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : MeasurableSpace Ω} {F : ℕ → Ω → ℝ} {g : Ω → ℝ} (hF : ∀ n, StronglyMeasurable[m] (F n))
    (hlim : ∀ᵐ p ∂μ, Tendsto (fun n => F n p) atTop (𝓝 (g p))) :
    AEStronglyMeasurable[m] g μ := by
  refine ⟨fun p => limUnder atTop (fun n => F n p),
    @StronglyMeasurable.limUnder ℕ Ω ℝ m _ _ atTop _ F _ _ hF, ?_⟩
  filter_upwards [hlim] with p hp
  exact hp.limUnder_eq.symm

end Papers.Holmstrom1979
