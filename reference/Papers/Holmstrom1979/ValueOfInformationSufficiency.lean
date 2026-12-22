/-
Holmström (1979), "Moral Hazard and Observability": *Proposition 3.*, printed p. 84; *Proof:*,
printed pp. 85–86. Full reference: `papers/README.md`.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Papers.Holmstrom1979.DominatingSharingRule
import Papers.Holmstrom1979.Informativeness

open Set

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_eq_of_hasDerivWithinAt_zero {A : Set ℝ} (hA : Convex ℝ A) {r : ℝ → ℝ}
    (hr : ∀ b ∈ A, HasDerivWithinAt r 0 A b) {b b' : ℝ} (hb : b ∈ A) (hb' : b' ∈ A) :
    r b' = r b := by
  have := hA.norm_image_sub_le_of_norm_hasDerivWithin_le (f := r) (f' := fun _ => (0 : ℝ))
    (C := 0) hr (fun _ _ => by simp) hb hb'
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

section Lin

variable {Y : Type*}

-- (Internal helper, not a book item.)
noncomputable def auxLin (S : Finset (ℝ × Y)) (c : ℝ × Y → ℝ) : (ℝ × Y → ℝ) →ₗ[ℝ] ℝ where
  toFun η := ∑ p ∈ S, c p * η p
  map_add' η ζ := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r η := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; ring

-- (Internal helper, not a book item.)
lemma auxLin_apply (S : Finset (ℝ × Y)) (c : ℝ × Y → ℝ) (η : ℝ × Y → ℝ) :
    auxLin S c η = ∑ p ∈ S, c p * η p := rfl

-- (Internal helper, not a book item.)
open Classical in
lemma auxLin_single (S : Finset (ℝ × Y)) (c : ℝ × Y → ℝ) {p : ℝ × Y} (hp : p ∈ S) :
    auxLin S c (fun q => if q = p then 1 else 0) = c p := by
  rw [auxLin_apply]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' S p c, if_pos hp]

end Lin

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] {M : SignalModel Y} {S : Finset (ℝ × Y)} {a : ℝ}
  {s : ℝ → ℝ}

-- (Internal helper, not a book item.)
lemma aux_noninformative_of_eq16 (H : AuxFiniteSetup M S a) (hA : IsPreconnected M.A)
    (h16 : ∀ b ∈ M.A, M.Eq16At b) : IsNoninformative M.A M.ν M.f := by
  classical
  have hconv : Convex ℝ M.A := Real.convex_iff_isPreconnected.2 hA
  have hscore : ∀ b ∈ M.A, ∀ p ∈ S, ∀ q ∈ S, 0 < auxWt M p → 0 < auxWt M q → p.1 = q.1 →
      M.fa p.1 p.2 b * M.f q.1 q.2 b = M.f p.1 p.2 b * M.fa q.1 q.2 b := by
    intro b hb p hp q hq hwp hwq hpq
    obtain ⟨hbar, hh⟩ := h16 b hb
    have hh' := (H.ae_iff _).1 hh
    have e1 := hh' p hp hwp
    have e2 := hh' q hq hwq
    have hfp := (H.f_pos hp hwp hb).ne'
    have hfq := (H.f_pos hq hwq hb).ne'
    have : M.fa p.1 p.2 b / M.f p.1 p.2 b = M.fa q.1 q.2 b / M.f q.1 q.2 b := by
      rw [e1, e2, hpq]
    rw [div_eq_div_iff hfp hfq] at this
    linarith
  have hratio : ∀ p ∈ S, ∀ q ∈ S, 0 < auxWt M p → 0 < auxWt M q → p.1 = q.1 → ∀ b ∈ M.A,
      M.f p.1 p.2 b / M.f q.1 q.2 b = M.f p.1 p.2 a / M.f q.1 q.2 a := by
    intro p hp q hq hwp hwq hpq b hb
    refine (aux_eq_of_hasDerivWithinAt_zero hconv (r := fun b => M.f p.1 p.2 b / M.f q.1 q.2 b)
      ?_ H.haA hb)
    intro b' hb'
    have hdp := ((H.std.derivs_wellDefined b' hb').2 p.1 p.2).1
    have hdq := ((H.std.derivs_wellDefined b' hb').2 q.1 q.2).1
    have hfq := (H.f_pos hq hwq hb').ne'
    have hd := hdp.div hdq hfq
    have h0 : (M.fa p.1 p.2 b' * M.f q.1 q.2 b' - M.f p.1 p.2 b' * M.fa q.1 q.2 b') /
        M.f q.1 q.2 b' ^ 2 = 0 := by
      rw [hscore b' hb' p hp q hq hwp hwq hpq, sub_self, zero_div]
    rw [h0] at hd
    exact hd
  let P : ℝ → Prop := fun x => ∃ q, q ∈ S ∧ q.1 = x ∧ 0 < auxWt M q
  refine ⟨fun x y => if hx : P x then M.f x y a / M.f (Classical.choose hx).1
      (Classical.choose hx).2 a else 0,
    fun x b => if hx : P x then M.f (Classical.choose hx).1 (Classical.choose hx).2 b else 0, ?_⟩
  intro b hb
  rw [H.ae_iff]
  intro p hp hwp
  have hPx : P p.1 := ⟨p, hp, rfl, hwp⟩
  simp only [dif_pos hPx]
  obtain ⟨hqS, hqx, hqw⟩ := Classical.choose_spec hPx
  set q := Classical.choose hPx with hq
  have hr := hratio p hp q hqS hwp hqw hqx.symm b hb
  have hfqb := (H.f_pos hqS hqw hb).ne'
  have hfqa := (H.f_pos hqS hqw H.haA).ne'
  rw [div_eq_div_iff hfqb hfqa] at hr
  field_simp
  linarith

-- (Internal helper, not a book item.)
lemma aux_false_of_eq16At (H : AuxFiniteSetup M S a) (hA : IsPreconnected M.A)
    (h21 : M.InFootnote21Class)
    (hinf : IsInformative M.A M.ν M.f) (h : M.Eq16At a) : False :=
  h21.elim (fun hall => hinf (aux_noninformative_of_eq16 H hA hall)) (fun hnone => hnone a H.haA h)

-- (Internal helper, not a book item.)
lemma aux_eq16At_of_pointwise (H : AuxFiniteSetup M S a) (κ : ℝ → ℝ)
    (h : ∀ p ∈ S, 0 < auxWt M p → M.fa p.1 p.2 a = κ p.1 * M.f p.1 p.2 a) : M.Eq16At a := by
  refine ⟨κ, ?_⟩
  rw [H.ae_iff]
  intro p hp hw
  rw [h p hp hw, mul_div_cancel_right₀ _ (H.f_pos hp hw H.haA).ne']

-- (Internal helper, not a book item.)
lemma auxPhi_eq_auxLin (η : ℝ × Y → ℝ) (b : ℝ) :
    auxPhi M S η b = auxLin S (fun p => auxWt M p * M.f p.1 p.2 b) η := by
  unfold auxPhi; rw [auxLin_apply]; apply Finset.sum_congr rfl; intro p _; ring

-- (Internal helper, not a book item.)
lemma auxPhi'_eq_auxLin (η : ℝ × Y → ℝ) (b : ℝ) :
    auxPhi' M S η b = auxLin S (fun p => auxWt M p * M.fa p.1 p.2 b) η := by
  unfold auxPhi'; rw [auxLin_apply]; apply Finset.sum_congr rfl; intro p _; ring

-- (Internal helper, not a book item.)
lemma auxPsi_eq_auxLin (η : ℝ × Y → ℝ) (b : ℝ) :
    auxPsi M S s η b = auxLin S (fun p => auxWt M p * auxMrs M s p * M.f p.1 p.2 b) η := by
  unfold auxPsi; rw [auxLin_apply]; apply Finset.sum_congr rfl; intro p _; ring

-- (Internal helper, not a book item.)
lemma aux_dominates_of_informative (H : AuxFiniteSetup M S a) (hint : a ∈ interior M.A)
    (hV : M.MarginalDisutilityPos)
    (hFa : M.FaNonpos) (hFa' : M.FaNegSomewhere) (h21 : M.InFootnote21Class)
    (hband : M.StrictlyInsideBand s) (hG : M.PrincipalMarginalUtilityPos)
    (hA : IsPreconnected M.A) (hU : M.AgentMarginalUtilityNonneg)
    (hsep : M.AgentChoiceWellSeparated s a) (hquad : M.AgentChoiceQuadraticGrowth s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBound s a) (hinf : IsInformative M.A M.ν M.f) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  classical
  set L1 := auxLin S (fun p => auxWt M p * M.f p.1 p.2 a) with hL1
  set L2 := auxLin S (fun p => auxWt M p * M.fa p.1 p.2 a) with hL2
  set L3 := auxLin S (fun p => auxWt M p * auxMrs M s p * M.f p.1 p.2 a) with hL3
  have hno16 : ∀ κ : ℝ → ℝ, ¬ (∀ p ∈ S, 0 < auxWt M p → M.fa p.1 p.2 a = κ p.1 * M.f p.1 p.2 a) :=
    fun κ h => aux_false_of_eq16At H hA h21 hinf (aux_eq16At_of_pointwise H κ h)
  by_cases hspan : ⨅ i, LinearMap.ker (![L1, L2] i) ≤ LinearMap.ker L3
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (mem_span_of_iInf_ker_le_ker hspan)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hpt : ∀ p ∈ S, 0 < auxWt M p →
        auxMrs M s p * M.f p.1 p.2 a = c 0 * M.f p.1 p.2 a + c 1 * M.fa p.1 p.2 a := by
      intro p hp hw
      have := congrArg (fun L => L (fun q => if q = p then 1 else 0)) hc
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
      rw [hL1, hL2, hL3, auxLin_single S _ hp, auxLin_single S _ hp, auxLin_single S _ hp] at this
      have hw' : auxWt M p ≠ 0 := hw.ne'
      apply mul_left_cancel₀ hw'
      linarith
    by_cases hc1 : c 1 = 0
    · have hC : ∀ p ∈ auxAtoms M S, auxMrs M s p = c 0 := by
        intro p hp
        have h := hpt p (mem_auxAtoms.1 hp).1 (mem_auxAtoms.1 hp).2
        rw [hc1, zero_mul, add_zero] at h
        exact mul_right_cancel₀ (H.f_pos (mem_auxAtoms.1 hp).1 (mem_auxAtoms.1 hp).2 H.haA).ne' h
      have hdir : ∃ η : ℝ × Y → ℝ, L1 η = 0 ∧ L2 η ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have hker : ⨅ i, LinearMap.ker (![L1] i) ≤ LinearMap.ker L2 := by
          intro η hη
          simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hη ⊢
          exact hcon η (by simpa using hη 0)
        obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
          (mem_span_of_iInf_ker_le_ker hker)
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hd
        apply hno16 (fun _ => d 0)
        intro p hp hw
        have := congrArg (fun L => L (fun q => if q = p then 1 else 0)) hd
        simp only [LinearMap.smul_apply, smul_eq_mul] at this
        rw [hL1, hL2, auxLin_single S _ hp, auxLin_single S _ hp] at this
        apply mul_left_cancel₀ hw.ne'
        linarith
      obtain ⟨η, hη1, hη2⟩ := hdir
      set η₁ : ℝ × Y → ℝ := fun p => (L2 η)⁻¹ * η p with hη₁
      have h1 : auxPhi M S η₁ a = 0 := by
        rw [hη₁, auxPhi_smul, auxPhi_eq_auxLin, ← hL1, hη1, mul_zero]
      have h2 : auxPhi' M S η₁ a = 1 := by
        rw [hη₁, auxPhi'_smul, auxPhi'_eq_auxLin, ← hL2, inv_mul_cancel₀ hη2]
      exact aux_dominates_of_caseC H hint hV hband hU hG hFa hFa' hsep hquad hquadlb hC h1 h2
    · exfalso
      apply hno16 (fun x => (deriv M.G (x - s x) / deriv M.U (s x) - c 0) / c 1)
      intro p hp hw
      have h := hpt p hp hw
      have hm : auxMrs M s p = deriv M.G (p.1 - s p.1) / deriv M.U (s p.1) := rfl
      rw [hm] at h
      field_simp
      linarith
  · have : ∃ η, (∀ i, ![L1, L2] i η = 0) ∧ L3 η ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hspan
      intro η hη
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hη
      exact hcon η hη
    obtain ⟨η, hη, hη3⟩ := this
    have hη1 : L1 η = 0 := by simpa using hη 0
    have hη2 : L2 η = 0 := by simpa using hη 1
    set η' : ℝ × Y → ℝ := fun p => (-(L3 η)⁻¹) * η p with hη'
    have h1 : auxPhi M S η' a = 0 := by
      rw [hη', auxPhi_smul, auxPhi_eq_auxLin, ← hL1, hη1, mul_zero]
    have h2 : auxPhi' M S η' a = 0 := by
      rw [hη', auxPhi'_smul, auxPhi'_eq_auxLin, ← hL2, hη2, mul_zero]
    have h3 : auxPsi M S s η' a = -1 := by
      rw [hη', auxPsi_smul, auxPsi_eq_auxLin, ← hL3, neg_mul, inv_mul_cancel₀ hη3]
    exact aux_dominates_of_caseA H hint hband hU hsep hquad h1 h2 h3

end SignalModel

end Papers.Holmstrom1979
