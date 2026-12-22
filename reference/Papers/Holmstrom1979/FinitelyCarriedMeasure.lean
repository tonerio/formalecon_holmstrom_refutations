/-
Holmström (1979), "Moral Hazard and Observability": *Proposition 3.*, printed p. 84; *Proof:*,
printed pp. 85–86. Full reference: `papers/README.md`.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
open scoped ENNReal

namespace Papers.Holmstrom1979

variable {X : Type*} [MeasurableSpace X]

-- (Internal helper, not a book item.)
lemma aux_ae_dirac_of_measurableSet {a : X} (ha : MeasurableSet ({a} : Set X)) (P : X → Prop)
    (h : P a) : ∀ᵐ x ∂(Measure.dirac a), P x :=
  Filter.mem_of_superset ((mem_ae_dirac_iff ha).2 rfl) (fun _ hx => (mem_singleton_iff.1 hx) ▸ h)

-- (Internal helper, not a book item.)
lemma aux_integrable_dirac_of_measurableSet {a : X} (ha : MeasurableSet ({a} : Set X))
    (F : X → ℝ) : Integrable F (Measure.dirac a) :=
  (integrable_const (F a)).congr (aux_ae_dirac_of_measurableSet ha (fun x => F a = F x) rfl)

-- (Internal helper, not a book item.)
lemma aux_integral_dirac_of_measurableSet {a : X} (ha : MeasurableSet ({a} : Set X))
    (F : X → ℝ) : ∫ x, F x ∂(Measure.dirac a) = F a := by
  have : ∫ x, F x ∂(Measure.dirac a) = ∫ _x, F a ∂(Measure.dirac a) :=
    integral_congr_ae (aux_ae_dirac_of_measurableSet ha (fun x => F x = F a) rfl)
  rw [this]; simp

-- (Internal helper, not a book item.)
lemma aux_ae_iff_of_carried {μ : Measure X} {S : Finset X} (hnull : μ (↑S)ᶜ = 0)
    (P : X → Prop) : (∀ᵐ x ∂μ, P x) ↔ ∀ p ∈ S, μ {p} ≠ 0 → P p := by
  constructor
  · intro hP p _ hp0
    by_contra hnp
    apply hp0
    rw [ae_iff] at hP
    exact measure_mono_null (fun x hx => by rw [mem_singleton_iff.mp hx]; exact hnp) hP
  · intro hP
    rw [ae_iff]
    have hsub : {x | ¬ P x} ⊆ (↑S)ᶜ ∪ ⋃ p ∈ S.filter (fun p => μ {p} = 0), ({p} : Set X) := by
      intro x hx
      by_cases hxS : x ∈ S
      · right
        simp only [mem_iUnion, mem_singleton_iff, Finset.mem_filter]
        refine ⟨x, ⟨hxS, ?_⟩, rfl⟩
        by_contra h0
        exact hx (hP x hxS h0)
      · left; exact hxS
    refine measure_mono_null hsub (measure_union_null hnull ?_)
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 ?_
    intro p hp
    exact (Finset.mem_filter.mp hp).2

-- (Internal helper, not a book item.)
lemma aux_measure_eq_sum_dirac_of_carried {μ : Measure X} {S : Finset X}
    (hS : ∀ p ∈ S, MeasurableSet ({p} : Set X)) (hnull : μ (↑S)ᶜ = 0) :
    μ = ∑ p ∈ S, μ {p} • Measure.dirac p := by
  classical
  ext T hT
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  have hSm : MeasurableSet (↑S : Set X) := by
    have : (↑S : Set X) = ⋃ p ∈ S, ({p} : Set X) := by ext; simp
    rw [this]; exact Finset.measurableSet_biUnion S (fun p hp => hS p hp)
  have h1 : μ T = μ (T ∩ ↑S) := by
    have := measure_inter_add_sdiff (μ := μ) T hSm
    rw [← this]
    have h0 : μ (T \ ↑S) = 0 := measure_mono_null (fun x hx => hx.2) hnull
    rw [h0, add_zero]
  rw [h1]
  have h2 : T ∩ ↑S = ⋃ p ∈ S.filter (· ∈ T), ({p} : Set X) := by
    ext x; simp [and_comm]
  rw [h2, measure_biUnion_finset]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' p hT, indicator]
    split_ifs <;> simp
  · intro p _ q _ hpq
    simp only [Function.onFun]
    exact disjoint_singleton.mpr hpq
  · intro p hp
    exact hS p (Finset.mem_filter.mp hp).1

-- (Internal helper, not a book item.)
lemma aux_integrable_of_carried {μ : Measure X} {S : Finset X}
    (hS : ∀ p ∈ S, MeasurableSet ({p} : Set X)) (hnull : μ (↑S)ᶜ = 0)
    (hfin : ∀ p ∈ S, μ {p} ≠ ∞) (F : X → ℝ) : Integrable F μ := by
  rw [aux_measure_eq_sum_dirac_of_carried hS hnull, integrable_finsetSum_measure]
  intro p hp
  exact (aux_integrable_dirac_of_measurableSet (hS p hp) F).smul_measure (hfin p hp)

-- (Internal helper, not a book item.)
lemma aux_integral_eq_sum_of_carried {μ : Measure X} {S : Finset X}
    (hS : ∀ p ∈ S, MeasurableSet ({p} : Set X)) (hnull : μ (↑S)ᶜ = 0)
    (hfin : ∀ p ∈ S, μ {p} ≠ ∞) (F : X → ℝ) :
    ∫ x, F x ∂μ = ∑ p ∈ S, (μ {p}).toReal * F p := by
  have hμ := aux_measure_eq_sum_dirac_of_carried hS hnull
  calc ∫ x, F x ∂μ = ∫ x, F x ∂(∑ p ∈ S, μ {p} • Measure.dirac p) := by rw [← hμ]
    _ = _ := ?_
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [integral_smul_measure, aux_integral_dirac_of_measurableSet (hS p hp), smul_eq_mul]
  · intro p hp
    exact (aux_integrable_dirac_of_measurableSet (hS p hp) F).smul_measure (hfin p hp)

-- (Internal helper, not a book item.)
lemma aux_setIntegral_eq_sum_of_carried {μ : Measure X} {S : Finset X}
    (hS : ∀ p ∈ S, MeasurableSet ({p} : Set X)) (hnull : μ (↑S)ᶜ = 0)
    (hfin : ∀ p ∈ S, μ {p} ≠ ∞) (F : X → ℝ) {T : Set X} (hT : MeasurableSet T) :
    ∫ x in T, F x ∂μ = ∑ p ∈ S, (μ {p}).toReal * T.indicator F p := by
  rw [← integral_indicator hT, aux_integral_eq_sum_of_carried hS hnull hfin]

-- (Internal helper, not a book item.)
lemma aux_measure_singleton_ne_top_of_integrable {μ : Measure X} {F : X → ℝ}
    (hF : Integrable F μ) {p : X} (hp : 0 < |F p|) : μ {p} ≠ ∞ := by
  have := hF.measure_norm_ge_lt_top (ε := |F p|) hp
  refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) this)
  intro x hx
  rw [mem_singleton_iff.mp hx]
  simp [Real.norm_eq_abs]

end Papers.Holmstrom1979
