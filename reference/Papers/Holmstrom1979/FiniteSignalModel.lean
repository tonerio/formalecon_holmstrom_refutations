/-
Holmström (1979), "Moral Hazard and Observability": *Proposition 3.*, printed p. 84; *Proof:*,
printed pp. 85–86. Full reference: `papers/README.md`.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Deriv
import Papers.Holmstrom1979.FinitelyCarriedMeasure
import Papers.Holmstrom1979.SignalModel

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_taylor_bound {φ φ' : ℝ → ℝ} {a r₀ φ'' : ℝ} (hr₀ : 0 < r₀)
    (hφ : ∀ t, |t - a| < r₀ → HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' φ'' a) :
    ∃ C r : ℝ, 0 < r ∧ ∀ b, |b - a| ≤ r → |φ b - φ a - φ' a * (b - a)| ≤ C * (b - a) ^ 2 := by
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.eventually_nhds_iff.1 (hφ'.isLittleO.def one_pos)
  refine ⟨|φ''| + 1, min (r₀ / 2) (r₁ / 2), lt_min (by linarith) (by linarith), ?_⟩
  intro b hb
  have hbr₀ : |b - a| < r₀ := lt_of_le_of_lt hb (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hbr₁ : |b - a| < r₁ := lt_of_le_of_lt hb (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hmem : ∀ t ∈ uIcc a b, |t - a| ≤ |b - a| := by
    intro t ht
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at ht
      rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]; linarith [ht.2]
    · rw [uIcc_of_ge hab] at ht
      rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]; linarith [ht.1]
  have hder : ∀ t ∈ uIcc a b, HasDerivWithinAt (fun t => φ t - φ' a * t) (φ' t - φ' a)
      (uIcc a b) t := by
    intro t ht
    have h1 := (hφ t (lt_of_le_of_lt (hmem t ht) hbr₀)).fun_sub
      ((hasDerivAt_id t).const_mul (φ' a))
    have h2 : HasDerivAt (fun t => φ t - φ' a * t) (φ' t - φ' a) t := by
      simpa using h1
    exact h2.hasDerivWithinAt
  have hbound : ∀ t ∈ uIcc a b, ‖φ' t - φ' a‖ ≤ (|φ''| + 1) * |b - a| := by
    intro t ht
    have h1 := hr₁' (show dist t a < r₁ by
      rw [Real.dist_eq]; exact lt_of_le_of_lt (hmem t ht) hbr₁)
    simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at h1
    have h2 : |φ' t - φ' a| ≤ |φ''| * |t - a| + |t - a| := by
      calc |φ' t - φ' a| = |(φ' t - φ' a - (t - a) * φ'') + (t - a) * φ''| := by ring_nf
        _ ≤ |φ' t - φ' a - (t - a) * φ''| + |(t - a) * φ''| := abs_add_le _ _
        _ ≤ |t - a| + |φ''| * |t - a| := by rw [abs_mul, mul_comm |t - a|]; linarith
        _ = _ := by ring
    rw [Real.norm_eq_abs]
    calc |φ' t - φ' a| ≤ (|φ''| + 1) * |t - a| := by linarith
      _ ≤ (|φ''| + 1) * |b - a| :=
        mul_le_mul_of_nonneg_left (hmem t ht) (by positivity)
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  have e : φ b - φ' a * b - (φ a - φ' a * a) = φ b - φ a - φ' a * (b - a) := by ring
  rw [e] at this
  calc |φ b - φ a - φ' a * (b - a)| ≤ (|φ''| + 1) * |b - a| * |b - a| := this
    _ = (|φ''| + 1) * (b - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

-- (Internal helper, not a book item.)
lemma aux_mem_nhds_of_mem_interior {A : Set ℝ} {a : ℝ} (hint : a ∈ interior A) :
    ∃ r₀ > 0, ∀ t, |t - a| < r₀ → A ∈ 𝓝 t := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  refine ⟨ε, hε, fun t ht => ?_⟩
  have htb : t ∈ Metric.ball a ε := by rw [Metric.mem_ball, Real.dist_eq]; exact ht
  exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds htb) hsub

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y]

-- (Internal helper, not a book item.)
noncomputable def auxWt (M : SignalModel Y) (p : ℝ × Y) : ℝ := (M.ν {p}).toReal

-- (Internal helper, not a book item.)
lemma auxWt_nonneg {M : SignalModel Y} (p : ℝ × Y) : 0 ≤ auxWt M p := ENNReal.toReal_nonneg

-- (Internal helper, not a book item.)
structure AuxFiniteSetup (M : SignalModel Y) (S : Finset (ℝ × Y)) (a : ℝ) : Prop where
  meas : ∀ p ∈ S, MeasurableSet ({p} : Set (ℝ × Y))
  null : M.ν (↑S)ᶜ = 0
  std : M.Standing
  haA : a ∈ M.A

namespace AuxFiniteSetup

variable {M : SignalModel Y} {S : Finset (ℝ × Y)} {a : ℝ} (H : AuxFiniteSetup M S a)
include H

-- (Internal helper, not a book item.)
lemma mass_ne_top : ∀ p ∈ S, M.ν {p} ≠ ∞ := by
  intro p hp
  by_cases h0 : M.ν {p} = 0
  · rw [h0]; exact ENNReal.zero_ne_top
  · have hpos : 0 < M.f p.1 p.2 a :=
      ((aux_ae_iff_of_carried H.null _).1 (H.std.support a H.haA)) p hp h0
    have hI : Integrable (fun q : ℝ × Y => M.f q.1 q.2 a) M.ν := (H.std.density a H.haA).1
    exact aux_measure_singleton_ne_top_of_integrable hI (by simp only [abs_pos]; exact hpos.ne')

-- (Internal helper, not a book item.)
lemma integral_eq (F : ℝ × Y → ℝ) : ∫ p, F p ∂M.ν = ∑ p ∈ S, auxWt M p * F p :=
  aux_integral_eq_sum_of_carried H.meas H.null H.mass_ne_top F

-- (Internal helper, not a book item.)
lemma integrable (F : ℝ × Y → ℝ) : Integrable F M.ν :=
  aux_integrable_of_carried H.meas H.null H.mass_ne_top F

-- (Internal helper, not a book item.)
lemma ae_iff (P : ℝ × Y → Prop) : (∀ᵐ p ∂M.ν, P p) ↔ ∀ p ∈ S, 0 < auxWt M p → P p := by
  rw [aux_ae_iff_of_carried H.null]
  constructor
  · intro h p hp hw
    exact h p hp (fun h0 => by simp [auxWt, h0] at hw)
  · intro h p hp h0
    exact h p hp (ENNReal.toReal_pos h0 (H.mass_ne_top p hp))

-- (Internal helper, not a book item.)
lemma f_pos {p : ℝ × Y} (hp : p ∈ S) (hw : 0 < auxWt M p) {b : ℝ} (hb : b ∈ M.A) :
    0 < M.f p.1 p.2 b :=
  (H.ae_iff _).1 (H.std.support b hb) p hp hw

-- (Internal helper, not a book item.)
lemma wf_nonneg {p : ℝ × Y} (hp : p ∈ S) {b : ℝ} (hb : b ∈ M.A) :
    0 ≤ auxWt M p * M.f p.1 p.2 b := by
  rcases (auxWt_nonneg (M := M) p).lt_or_eq with hw | hw
  · exact mul_nonneg hw.le (H.f_pos hp hw hb).le
  · rw [← hw, zero_mul]

-- (Internal helper, not a book item.)
lemma sum_wf {b : ℝ} (hb : b ∈ M.A) : ∑ p ∈ S, auxWt M p * M.f p.1 p.2 b = 1 := by
  rw [← H.integral_eq (fun p => M.f p.1 p.2 b)]
  exact (H.std.density b hb).2

-- (Internal helper, not a book item.)
lemma agentEU_eq (σ : ℝ → Y → ℝ) {b : ℝ} (hb : b ∈ M.A) :
    M.agentEU σ b = ∑ p ∈ S, auxWt M p * (M.U (σ p.1 p.2) * M.f p.1 p.2 b) - M.V b := by
  unfold SignalModel.agentEU
  rw [H.integral_eq]
  have h1 := H.sum_wf hb
  calc ∑ p ∈ S, auxWt M p * ((M.U (σ p.1 p.2) - M.V b) * M.f p.1 p.2 b)
      = ∑ p ∈ S, auxWt M p * (M.U (σ p.1 p.2) * M.f p.1 p.2 b) -
          M.V b * ∑ p ∈ S, auxWt M p * M.f p.1 p.2 b := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro p _; ring
    _ = _ := by rw [h1, mul_one]

-- (Internal helper, not a book item.)
lemma principalEU_eq (σ : ℝ → Y → ℝ) (b : ℝ) :
    M.principalEU σ b = ∑ p ∈ S, auxWt M p * (M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 b) := by
  unfold SignalModel.principalEU; rw [H.integral_eq]

-- (Internal helper, not a book item.)
lemma payoffDist_eq (t b : ℝ) :
    M.payoffDist t b = ∑ p ∈ S, auxWt M p * (if p.1 ≤ t then M.f p.1 p.2 b else 0) := by
  unfold SignalModel.payoffDist
  rw [aux_setIntegral_eq_sum_of_carried H.meas H.null H.mass_ne_top _
    (measurable_fst measurableSet_Iic)]
  apply Finset.sum_congr rfl; intro p _
  congr 1

-- (Internal helper, not a book item.)
lemma inClass_iff (σ : ℝ → Y → ℝ) :
    M.InClass σ ↔ ∀ p ∈ S, 0 < auxWt M p → σ p.1 p.2 ∈ Icc M.c (M.d + p.1) := by
  unfold SignalModel.InClass
  rw [H.ae_iff (fun p => σ p.1 p.2 ∈ Icc M.c (M.d + p.1))]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => H.integrable _⟩⟩

end AuxFiniteSetup

section Calc

variable {M : SignalModel Y} (hM : M.Standing)
include hM

-- (Internal helper, not a book item.)
lemma aux_continuous_U : Continuous M.U := hM.agent_riskAverse.1.continuous

-- (Internal helper, not a book item.)
lemma aux_continuous_G : Continuous M.G := hM.principal_concave.1.continuous

-- (Internal helper, not a book item.)
lemma aux_strictAnti_deriv_U : StrictAnti (deriv M.U) :=
  strictAnti_of_deriv_neg hM.agent_riskAverse.2.2

-- (Internal helper, not a book item.)
lemma aux_antitone_deriv_G : Antitone (deriv M.G) :=
  antitone_of_deriv_nonpos hM.principal_concave.2.1 hM.principal_concave.2.2

-- (Internal helper, not a book item.)
lemma aux_concaveOn_U : ConcaveOn ℝ univ M.U :=
  concaveOn_univ_of_deriv2_nonpos hM.agent_riskAverse.1 hM.agent_riskAverse.2.1
    (fun x => by simpa using (hM.agent_riskAverse.2.2 x).le)

-- (Internal helper, not a book item.)
lemma aux_concaveOn_G : ConcaveOn ℝ univ M.G :=
  concaveOn_univ_of_deriv2_nonpos hM.principal_concave.1 hM.principal_concave.2.1
    (fun x => by simpa using hM.principal_concave.2.2 x)

-- (Internal helper, not a book item.)
lemma aux_hasStrictDerivAt_U (x : ℝ) : HasStrictDerivAt M.U (deriv M.U x) x := by
  have hC1 : ContDiff ℝ 1 M.U :=
    contDiff_one_iff_deriv.2 ⟨hM.agent_riskAverse.1, hM.agent_riskAverse.2.1.continuous⟩
  exact hC1.contDiffAt.hasStrictDerivAt (by norm_num)

-- (Internal helper, not a book item.)
lemma aux_hasDerivAt_G (x : ℝ) : HasDerivAt M.G (deriv M.G x) x :=
  (hM.principal_concave.1 x).hasDerivAt

-- (Internal helper, not a book item.)
lemma aux_deriv_U_pos {lo hi : ℝ} (h : ∀ t ∈ Icc lo hi, 0 ≤ deriv M.U t) {x : ℝ}
    (hx : x ∈ Ico lo hi) : 0 < deriv M.U x :=
  lt_of_le_of_lt (h hi ⟨hx.1.trans hx.2.le, le_rfl⟩) (aux_strictAnti_deriv_U hM hx.2)

-- (Internal helper, not a book item.)
lemma aux_strictMonoOn_U {lo hi : ℝ} (h : ∀ t ∈ Icc lo hi, 0 ≤ deriv M.U t) :
    StrictMonoOn M.U (Icc lo hi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc lo hi) (aux_continuous_U hM).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  exact aux_deriv_U_pos hM h ⟨hx.1.le, hx.2⟩

-- (Internal helper, not a book item.)
lemma aux_strictMonoOn_G {lo hi : ℝ} (h : ∀ t ∈ Icc lo hi, 0 < deriv M.G t) :
    StrictMonoOn M.G (Icc lo hi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc lo hi) (aux_continuous_G hM).continuousOn
  intro x hx
  exact h x (interior_subset hx)

end Calc

section Pert

variable {M : SignalModel Y} {S : Finset (ℝ × Y)} {a : ℝ}

-- (Internal helper, not a book item.)
noncomputable def auxUinv (hM : M.Standing) (z : ℝ) : ℝ → ℝ :=
  if hz : deriv M.U z ≠ 0 then
    (aux_hasStrictDerivAt_U hM z).localInverse M.U (deriv M.U z) z hz
  else fun _ => z

-- (Internal helper, not a book item.)
lemma auxUinv_spec (hM : M.Standing) {z : ℝ} (hz : deriv M.U z ≠ 0) :
    (∀ᶠ y in 𝓝 (M.U z), M.U (auxUinv hM z y) = y) ∧ auxUinv hM z (M.U z) = z ∧
    HasDerivAt (auxUinv hM z) (deriv M.U z)⁻¹ (M.U z) := by
  have e : auxUinv hM z =
      (aux_hasStrictDerivAt_U hM z).localInverse M.U (deriv M.U z) z hz := by
    unfold auxUinv; rw [dif_pos hz]
  rw [e]
  exact ⟨(aux_hasStrictDerivAt_U hM z).eventually_right_inverse hz,
    ((aux_hasStrictDerivAt_U hM z).eventually_left_inverse hz).self_of_nhds,
    ((aux_hasStrictDerivAt_U hM z).to_localInverse hz).hasDerivAt⟩

-- (Internal helper, not a book item.)
noncomputable def auxAtoms (M : SignalModel Y) (S : Finset (ℝ × Y)) : Finset (ℝ × Y) :=
  S.filter (fun p => 0 < auxWt M p)

-- (Internal helper, not a book item.)
lemma mem_auxAtoms {p : ℝ × Y} : p ∈ auxAtoms M S ↔ p ∈ S ∧ 0 < auxWt M p := Finset.mem_filter

-- (Internal helper, not a book item.)
open Classical in
noncomputable def auxPert (hM : M.Standing) (S : Finset (ℝ × Y)) (s : ℝ → ℝ) (η : ℝ × Y → ℝ)
    (θ : ℝ) : ℝ → Y → ℝ :=
  fun x y => if (x, y) ∈ auxAtoms M S then auxUinv hM (s x) (M.U (s x) + θ * η (x, y)) else s x

-- (Internal helper, not a book item.)
noncomputable def auxMrs (M : SignalModel Y) (s : ℝ → ℝ) (p : ℝ × Y) : ℝ :=
  deriv M.G (p.1 - s p.1) / deriv M.U (s p.1)

-- (Internal helper, not a book item.)
noncomputable def auxPhi (M : SignalModel Y) (S : Finset (ℝ × Y)) (η : ℝ × Y → ℝ) (b : ℝ) : ℝ :=
  ∑ p ∈ S, auxWt M p * (η p * M.f p.1 p.2 b)

-- (Internal helper, not a book item.)
noncomputable def auxPsi (M : SignalModel Y) (S : Finset (ℝ × Y)) (s : ℝ → ℝ) (η : ℝ × Y → ℝ)
    (b : ℝ) : ℝ :=
  ∑ p ∈ S, auxWt M p * (auxMrs M s p * η p * M.f p.1 p.2 b)

-- (Internal helper, not a book item.)
lemma aux_tendsto_affine (u v : ℝ) : Tendsto (fun θ : ℝ => u + θ * v) (𝓝 0) (𝓝 u) := by
  have : Continuous (fun θ : ℝ => u + θ * v) := by fun_prop
  simpa using this.tendsto 0

-- (Internal helper, not a book item.)
lemma auxWt_eq_zero_of_notMem_auxAtoms {p : ℝ × Y} (hp : p ∈ S) (hna : p ∉ auxAtoms M S) :
    auxWt M p = 0 := by
  have : ¬ 0 < auxWt M p := fun h => hna (mem_auxAtoms.2 ⟨hp, h⟩)
  exact le_antisymm (not_lt.mp this) (auxWt_nonneg p)

-- (Internal helper, not a book item.)
lemma aux_band_at (H : AuxFiniteSetup M S a) {s : ℝ → ℝ} (hband : M.StrictlyInsideBand s)
    {p : ℝ × Y} (hp : p ∈ auxAtoms M S) : M.c < s p.1 ∧ s p.1 < M.d + p.1 :=
  (H.ae_iff _).1 hband p (mem_auxAtoms.1 hp).1 (mem_auxAtoms.1 hp).2

-- (Internal helper, not a book item.)
lemma aux_deriv_U_pos_at (H : AuxFiniteSetup M S a) {s : ℝ → ℝ}
    (hband : M.StrictlyInsideBand s) (hU : M.AgentMarginalUtilityNonneg) {p : ℝ × Y}
    (hp : p ∈ auxAtoms M S) : 0 < deriv M.U (s p.1) := by
  have hb := aux_band_at H hband hp
  exact aux_deriv_U_pos H.std ((H.ae_iff _).1 hU p (mem_auxAtoms.1 hp).1 (mem_auxAtoms.1 hp).2)
    ⟨hb.1.le, hb.2⟩

-- (Internal helper, not a book item.)
lemma auxPert_at (hM : M.Standing) {s : ℝ → ℝ} (η : ℝ × Y → ℝ) {p : ℝ × Y}
    (hp : p ∈ auxAtoms M S) (θ : ℝ) :
    auxPert hM S s η θ p.1 p.2 = auxUinv hM (s p.1) (M.U (s p.1) + θ * η p) := by
  classical
  unfold auxPert; rw [if_pos (by simpa using hp)]

-- (Internal helper, not a book item.)
lemma auxPert_U (H : AuxFiniteSetup M S a) {s : ℝ → ℝ} (hband : M.StrictlyInsideBand s)
    (hU : M.AgentMarginalUtilityNonneg) (η : ℝ × Y → ℝ) {p : ℝ × Y} (hp : p ∈ auxAtoms M S) :
    ∀ᶠ θ in 𝓝 0, M.U (auxPert H.std S s η θ p.1 p.2) = M.U (s p.1) + θ * η p := by
  have hz := (aux_deriv_U_pos_at H hband hU hp).ne'
  have h1 := (auxUinv_spec H.std hz).1
  filter_upwards [(aux_tendsto_affine (M.U (s p.1)) (η p)).eventually h1] with θ hθ
  rw [auxPert_at H.std η hp]; exact hθ

-- (Internal helper, not a book item.)
lemma auxPert_tendsto (H : AuxFiniteSetup M S a) {s : ℝ → ℝ} (hband : M.StrictlyInsideBand s)
    (hU : M.AgentMarginalUtilityNonneg) (η : ℝ × Y → ℝ) {p : ℝ × Y} (hp : p ∈ auxAtoms M S) :
    Tendsto (fun θ => auxPert H.std S s η θ p.1 p.2) (𝓝 0) (𝓝 (s p.1)) := by
  have hz := (aux_deriv_U_pos_at H hband hU hp).ne'
  obtain ⟨-, h2, h3⟩ := auxUinv_spec H.std hz
  have hc := h3.continuousAt.tendsto.comp (aux_tendsto_affine (M.U (s p.1)) (η p))
  rw [h2] at hc
  refine hc.congr (fun θ => ?_)
  simp only [Function.comp]; rw [auxPert_at H.std η hp]

-- (Internal helper, not a book item.)
lemma auxPert_mem (H : AuxFiniteSetup M S a) {s : ℝ → ℝ} (hband : M.StrictlyInsideBand s)
    (hU : M.AgentMarginalUtilityNonneg) (η : ℝ × Y → ℝ) {p : ℝ × Y} (hp : p ∈ auxAtoms M S) :
    ∀ᶠ θ in 𝓝 0, auxPert H.std S s η θ p.1 p.2 ∈ Ioo M.c (M.d + p.1) := by
  have hb := aux_band_at H hband hp
  exact (auxPert_tendsto H hband hU η hp).eventually (isOpen_Ioo.mem_nhds ⟨hb.1, hb.2⟩)

-- (Internal helper, not a book item.)
lemma auxPert_zero (H : AuxFiniteSetup M S a) {s : ℝ → ℝ} (hband : M.StrictlyInsideBand s)
    (hU : M.AgentMarginalUtilityNonneg) (η : ℝ × Y → ℝ) {p : ℝ × Y} (hp : p ∈ auxAtoms M S) :
    auxPert H.std S s η 0 p.1 p.2 = s p.1 := by
  have hz := (aux_deriv_U_pos_at H hband hU hp).ne'
  rw [auxPert_at H.std η hp, zero_mul, add_zero, (auxUinv_spec H.std hz).2.1]

-- (Internal helper, not a book item.)
lemma auxPert_G_hasDerivAt (H : AuxFiniteSetup M S a) {s : ℝ → ℝ}
    (hband : M.StrictlyInsideBand s) (hU : M.AgentMarginalUtilityNonneg) (η : ℝ × Y → ℝ)
    {p : ℝ × Y} (hp : p ∈ auxAtoms M S) :
    HasDerivAt (fun θ => M.G (p.1 - auxPert H.std S s η θ p.1 p.2))
      (-(auxMrs M s p * η p)) 0 := by
  have hz := (aux_deriv_U_pos_at H hband hU hp).ne'
  obtain ⟨-, h2, h3⟩ := auxUinv_spec H.std hz
  have hin : HasDerivAt (fun θ : ℝ => M.U (s p.1) + θ * η p) (η p) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (η p)).const_add (M.U (s p.1))
    simpa using this
  have hσ := h3.comp_of_eq 0 hin (by simp)
  have hlin := hσ.const_sub p.1
  have hG' := (aux_hasDerivAt_G H.std (p.1 - s p.1)).comp_of_eq 0 hlin
    (by simp [Function.comp, h2])
  have hfun : (fun θ => M.G (p.1 - auxPert H.std S s η θ p.1 p.2)) =
      M.G ∘ (fun θ => p.1 - (auxUinv H.std (s p.1) ∘ fun θ => M.U (s p.1) + θ * η p) θ) := by
    funext θ; simp only [Function.comp]; rw [auxPert_at H.std η hp]
  rw [hfun]
  refine hG'.congr_deriv ?_
  simp only [auxMrs, div_eq_mul_inv]; ring

-- (Internal helper, not a book item.)
lemma auxPert_agentEU (H : AuxFiniteSetup M S a) {s : ℝ → ℝ} (hband : M.StrictlyInsideBand s)
    (hU : M.AgentMarginalUtilityNonneg) (η : ℝ × Y → ℝ) : ∀ᶠ θ in 𝓝 0, ∀ b ∈ M.A,
    M.agentEU (auxPert H.std S s η θ) b = M.agentEU (payoffOnly s) b + θ * auxPhi M S η b := by
  have hall : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ p ∈ auxAtoms M S,
      M.U (auxPert H.std S s η θ p.1 p.2) = M.U (s p.1) + θ * η p :=
    (eventually_all_finset _).2 (fun p hp => auxPert_U H hband hU η hp)
  filter_upwards [hall] with θ hθ b hb
  rw [H.agentEU_eq _ hb, H.agentEU_eq _ hb, auxPhi]
  have : ∑ p ∈ S, auxWt M p * (M.U (auxPert H.std S s η θ p.1 p.2) * M.f p.1 p.2 b) =
      ∑ p ∈ S, auxWt M p * (M.U (payoffOnly s p.1 p.2) * M.f p.1 p.2 b) +
        θ * ∑ p ∈ S, auxWt M p * (η p * M.f p.1 p.2 b) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p hp
    by_cases hpa : p ∈ auxAtoms M S
    · rw [hθ p hpa]; simp only [payoffOnly]; ring
    · rw [auxWt_eq_zero_of_notMem_auxAtoms hp hpa]; ring
  rw [this]; ring

-- (Internal helper, not a book item.)
lemma auxPert_inClass (H : AuxFiniteSetup M S a) {s : ℝ → ℝ} (hband : M.StrictlyInsideBand s)
    (hU : M.AgentMarginalUtilityNonneg) (η : ℝ × Y → ℝ) :
    ∀ᶠ θ in 𝓝 0, M.InClass (auxPert H.std S s η θ) := by
  have hall := (eventually_all_finset (auxAtoms M S)).2
    (fun p hp => auxPert_mem H hband hU η hp)
  filter_upwards [hall] with θ hθ
  rw [H.inClass_iff]
  intro p hp hw
  exact Ioo_subset_Icc_self (hθ p (mem_auxAtoms.2 ⟨hp, hw⟩))

-- (Internal helper, not a book item.)
lemma auxPert_principalEU (H : AuxFiniteSetup M S a) {s : ℝ → ℝ}
    (hband : M.StrictlyInsideBand s) (hU : M.AgentMarginalUtilityNonneg) (η : ℝ × Y → ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ θ in 𝓝 0, ∀ b ∈ M.A,
    |M.principalEU (auxPert H.std S s η θ) b - M.principalEU (payoffOnly s) b +
      θ * auxPsi M S s η b| ≤ ε * |θ| := by
  have hloc : ∀ p ∈ auxAtoms M S, ∀ᶠ θ in 𝓝 (0 : ℝ),
      |M.G (p.1 - auxPert H.std S s η θ p.1 p.2) - M.G (p.1 - s p.1) + θ * (auxMrs M s p * η p)|
        ≤ ε * |θ| := by
    intro p hp
    have hd := (auxPert_G_hasDerivAt H hband hU η hp).isLittleO
    filter_upwards [hd.def hε] with θ hθ
    rw [auxPert_zero H hband hU η hp] at hθ
    simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs] at hθ
    have e : M.G (p.1 - auxPert H.std S s η θ p.1 p.2) - M.G (p.1 - s p.1) +
        θ * (auxMrs M s p * η p) =
        M.G (p.1 - auxPert H.std S s η θ p.1 p.2) - M.G (p.1 - s p.1) -
        θ * -(auxMrs M s p * η p) := by
      ring
    rw [e]; exact hθ
  have hall := (eventually_all_finset (auxAtoms M S)).2 hloc
  filter_upwards [hall] with θ hθ b hb
  rw [H.principalEU_eq, H.principalEU_eq, auxPsi]
  have heq : ∑ p ∈ S, auxWt M p * (M.G (p.1 - auxPert H.std S s η θ p.1 p.2) * M.f p.1 p.2 b) -
      ∑ p ∈ S, auxWt M p * (M.G (p.1 - payoffOnly s p.1 p.2) * M.f p.1 p.2 b) +
      θ * ∑ p ∈ S, auxWt M p * (auxMrs M s p * η p * M.f p.1 p.2 b) =
      ∑ p ∈ S, auxWt M p * M.f p.1 p.2 b * (M.G (p.1 - auxPert H.std S s η θ p.1 p.2) -
        M.G (p.1 - s p.1) + θ * (auxMrs M s p * η p)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _; simp only [payoffOnly]; ring
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ S, |auxWt M p * M.f p.1 p.2 b * (M.G (p.1 - auxPert H.std S s η θ p.1 p.2) -
        M.G (p.1 - s p.1) + θ * (auxMrs M s p * η p))|
      ≤ ∑ p ∈ S, auxWt M p * M.f p.1 p.2 b * (ε * |θ|) := by
        apply Finset.sum_le_sum; intro p hp
        rw [abs_mul, abs_of_nonneg (H.wf_nonneg hp hb)]
        by_cases hpa : p ∈ auxAtoms M S
        · exact mul_le_mul_of_nonneg_left (hθ p hpa) (H.wf_nonneg hp hb)
        · rw [auxWt_eq_zero_of_notMem_auxAtoms hp hpa]; simp
    _ = ε * |θ| := by rw [← Finset.sum_mul, H.sum_wf hb, one_mul]

end Pert

section Phi

variable {M : SignalModel Y} {S : Finset (ℝ × Y)} {a : ℝ}

-- (Internal helper, not a book item.)
noncomputable def auxPhi' (M : SignalModel Y) (S : Finset (ℝ × Y)) (η : ℝ × Y → ℝ) (b : ℝ) : ℝ :=
  ∑ p ∈ S, auxWt M p * (η p * M.fa p.1 p.2 b)

-- (Internal helper, not a book item.)
lemma auxPhi_hasDerivAt (H : AuxFiniteSetup M S a) (η : ℝ × Y → ℝ) {t : ℝ} (ht : t ∈ M.A)
    (hA : M.A ∈ 𝓝 t) : HasDerivAt (auxPhi M S η) (auxPhi' M S η t) t := by
  unfold auxPhi auxPhi'
  have : HasDerivAt (fun b => ∑ p ∈ S, auxWt M p * (η p * M.f p.1 p.2 b))
      (∑ p ∈ S, auxWt M p * (η p * M.fa p.1 p.2 t)) t := by
    apply HasDerivAt.fun_sum
    intro p _
    exact (((H.std.derivs_wellDefined t ht).2 p.1 p.2).1.hasDerivAt hA).const_mul (η p)
      |>.const_mul (auxWt M p)
  exact this

-- (Internal helper, not a book item.)
lemma auxPhi'_hasDerivAt (H : AuxFiniteSetup M S a) (η : ℝ × Y → ℝ) (hA : M.A ∈ 𝓝 a) :
    HasDerivAt (auxPhi' M S η) (∑ p ∈ S, auxWt M p * (η p * M.faa p.1 p.2 a)) a := by
  unfold auxPhi'
  apply HasDerivAt.fun_sum
  intro p _
  exact (((H.std.derivs_wellDefined a H.haA).2 p.1 p.2).2.hasDerivAt hA).const_mul (η p)
    |>.const_mul (auxWt M p)

-- (Internal helper, not a book item.)
lemma auxPhi_taylor (H : AuxFiniteSetup M S a) (hint : a ∈ interior M.A) (η : ℝ × Y → ℝ) :
    ∃ C r : ℝ, 0 < r ∧ ∀ b, |b - a| ≤ r →
      |auxPhi M S η b - auxPhi M S η a - auxPhi' M S η a * (b - a)| ≤ C * (b - a) ^ 2 := by
  obtain ⟨r₀, hr₀, hnhds⟩ := aux_mem_nhds_of_mem_interior hint
  refine aux_taylor_bound hr₀ (fun t ht => auxPhi_hasDerivAt H η ?_ (hnhds t ht))
    (auxPhi'_hasDerivAt H η (mem_interior_iff_mem_nhds.1 hint))
  exact mem_of_mem_nhds (hnhds t ht)

-- (Internal helper, not a book item.)
lemma auxPhi_abs_le (H : AuxFiniteSetup M S a) (η : ℝ × Y → ℝ) {b : ℝ} (hb : b ∈ M.A) :
    |auxPhi M S η b| ≤ ∑ p ∈ S, |η p| := by
  unfold auxPhi
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have h1 : auxWt M p * M.f p.1 p.2 b ≤ 1 := by
    rw [← H.sum_wf hb]
    exact Finset.single_le_sum (f := fun q => auxWt M q * M.f q.1 q.2 b)
      (fun q hq => H.wf_nonneg hq hb) hp
  rcases (auxWt_nonneg (M := M) p).lt_or_eq with hw | hw
  · have hf := H.f_pos hp hw hb
    calc |auxWt M p * (η p * M.f p.1 p.2 b)| = |η p| * (auxWt M p * M.f p.1 p.2 b) := by
          rw [abs_mul, abs_mul, abs_of_pos hw, abs_of_pos hf]; ring
      _ ≤ |η p| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |η p| := mul_one _
  · rw [← hw]; simp

-- (Internal helper, not a book item.)
lemma auxPhi_const (H : AuxFiniteSetup M S a) (δ : ℝ) {b : ℝ} (hb : b ∈ M.A) :
    auxPhi M S (fun _ => δ) b = δ := by
  unfold auxPhi
  rw [show (∑ p ∈ S, auxWt M p * (δ * M.f p.1 p.2 b)) =
      δ * ∑ p ∈ S, auxWt M p * M.f p.1 p.2 b by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring, H.sum_wf hb, mul_one]

-- (Internal helper, not a book item.)
lemma auxPhi_add (η ζ : ℝ × Y → ℝ) (b : ℝ) :
    auxPhi M S (fun p => η p + ζ p) b = auxPhi M S η b + auxPhi M S ζ b := by
  unfold auxPhi; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _; ring

-- (Internal helper, not a book item.)
lemma auxPsi_add (s : ℝ → ℝ) (η ζ : ℝ × Y → ℝ) (b : ℝ) :
    auxPsi M S s (fun p => η p + ζ p) b = auxPsi M S s η b + auxPsi M S s ζ b := by
  unfold auxPsi; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _; ring

-- (Internal helper, not a book item.)
lemma auxPsi_smul (s : ℝ → ℝ) (c : ℝ) (η : ℝ × Y → ℝ) (b : ℝ) :
    auxPsi M S s (fun p => c * η p) b = c * auxPsi M S s η b := by
  unfold auxPsi; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring

-- (Internal helper, not a book item.)
lemma auxPhi_smul (c : ℝ) (η : ℝ × Y → ℝ) (b : ℝ) :
    auxPhi M S (fun p => c * η p) b = c * auxPhi M S η b := by
  unfold auxPhi; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring

-- (Internal helper, not a book item.)
lemma auxPhi'_smul (c : ℝ) (η : ℝ × Y → ℝ) (b : ℝ) :
    auxPhi' M S (fun p => c * η p) b = c * auxPhi' M S η b := by
  unfold auxPhi'; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring

-- (Internal helper, not a book item.)
lemma aux_sum_auxWt_fa_eq_zero (H : AuxFiniteSetup M S a) (hint : a ∈ interior M.A) :
    ∑ p ∈ S, auxWt M p * M.fa p.1 p.2 a = 0 := by
  have hA := mem_interior_iff_mem_nhds.1 hint
  have h1 : HasDerivWithinAt (fun b => ∑ p ∈ S, auxWt M p * M.f p.1 p.2 b)
      (∑ p ∈ S, auxWt M p * M.fa p.1 p.2 a) M.A a := by
    apply HasDerivWithinAt.fun_sum; intro p _
    exact ((H.std.derivs_wellDefined a H.haA).2 p.1 p.2).1.const_mul (auxWt M p)
  have h2 : HasDerivWithinAt (fun b => ∑ p ∈ S, auxWt M p * M.f p.1 p.2 b) 0 M.A a := by
    have : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 M.A a := hasDerivWithinAt_const _ _ _
    exact this.congr_of_mem (fun b hb => H.sum_wf hb) H.haA
  exact (uniqueDiffWithinAt_of_mem_nhds hA).eq_deriv _ h1 h2

end Phi

end SignalModel

end Papers.Holmstrom1979
