/-
Holmström (1979), "Moral Hazard and Observability": *Proposition 3.*, printed p. 84; *Proof:*,
printed pp. 85–86. Full reference: `papers/README.md`.
-/
import Papers.Holmstrom1979.FiniteSignalModel

open Set Filter Topology

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
noncomputable def auxDsum (X : Finset ℝ) (q : ℝ → ℝ) (z : ℝ) : ℝ := ∑ x ∈ X.filter (· ≤ z), q x

-- (Internal helper, not a book item.)
lemma auxDsum_insert_of_lt {X : Finset ℝ} {a z : ℝ} (q : ℝ → ℝ) (hz : z < a) :
    auxDsum (insert a X) q z = auxDsum X q z := by
  unfold auxDsum
  rw [Finset.filter_insert, if_neg (not_le.mpr hz)]

-- (Internal helper, not a book item.)
lemma aux_sum_eq_auxDsum_of_le {X : Finset ℝ} {M : ℝ} (q : ℝ → ℝ) (hM : ∀ x ∈ X, x ≤ M) :
    ∑ x ∈ X, q x = auxDsum X q M := by
  unfold auxDsum; rw [Finset.filter_true_of_mem hM]

-- (Internal helper, not a book item.)
lemma aux_abel_induction (g q : ℝ → ℝ) (X : Finset ℝ) :
    ∀ M, (∀ x ∈ X, x ≤ M) → M ∈ X → MonotoneOn g X → (∀ z ∈ X, auxDsum X q z ≤ 0) →
      g M * ∑ x ∈ X, q x ≤ ∑ x ∈ X, g x * q x ∧
      (StrictMonoOn g X → (∃ z ∈ X, z < M ∧ auxDsum X q z < 0) →
        g M * ∑ x ∈ X, q x < ∑ x ∈ X, g x * q x) := by
  classical
  induction X using Finset.induction_on_max with
  | empty => intro M _ hM; simp at hM
  | insert a s hlt ih =>
    intro M hle hMmem hmono hD
    have ha_s : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hMa : M = a := by
      rcases Finset.mem_insert.mp hMmem with h | h
      · exact h
      · exact absurd (hle a (Finset.mem_insert_self a s)) (not_le.mpr (hlt M h))
    subst hMa
    rw [Finset.sum_insert ha_s, Finset.sum_insert ha_s]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.sum_empty, add_zero]
      refine ⟨le_rfl, fun _ ⟨z, hz, hzM, _⟩ => ?_⟩
      rcases Finset.mem_insert.mp hz with h | h
      · exact absurd h (ne_of_lt hzM)
      · exact absurd h (Finset.notMem_empty z)
    · set M' := s.max' hs with hM'
      have hM's : M' ∈ s := s.max'_mem hs
      have hleM' : ∀ x ∈ s, x ≤ M' := fun x hx => s.le_max' x hx
      have hM'lt : M' < M := hlt M' hM's
      have hmono' : MonotoneOn g s := hmono.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
      have hD' : ∀ z ∈ s, auxDsum s q z ≤ 0 := by
        intro z hz
        rw [← auxDsum_insert_of_lt q (hlt z hz)]
        exact hD z (Finset.mem_insert_of_mem hz)
      obtain ⟨ih1, ih2⟩ := ih M' hleM' hM's hmono' hD'
      have hsumD : ∑ x ∈ s, q x = auxDsum (insert M s) q M' := by
        rw [auxDsum_insert_of_lt q hM'lt]; exact aux_sum_eq_auxDsum_of_le q hleM'
      have hD'M' : auxDsum (insert M s) q M' ≤ 0 := hD M' (Finset.mem_insert_of_mem hM's)
      have hgM' : g M' ≤ g M := hmono (Finset.mem_insert_of_mem hM's) (Finset.mem_insert_self M s)
        hM'lt.le
      refine ⟨?_, ?_⟩
      · rw [hsumD] at ih1 ⊢
        nlinarith
      · intro hsm ⟨z, hz, hzM, hDz⟩
        have hzs : z ∈ s := by
          rcases Finset.mem_insert.mp hz with h | h
          · exact absurd h (ne_of_lt hzM)
          · exact h
        have hgM'' : g M' < g M :=
          hsm (Finset.mem_insert_of_mem hM's) (Finset.mem_insert_self M s) hM'lt
        rcases (hleM' z hzs).lt_or_eq with hzlt | hzeq
        · have hsm' : StrictMonoOn g s :=
            hsm.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
          have hDz' : auxDsum s q z < 0 := by rw [← auxDsum_insert_of_lt q (hlt z hzs)]; exact hDz
          have := ih2 hsm' ⟨z, hzs, hzlt, hDz'⟩
          rw [hsumD] at this ⊢
          nlinarith
        · rw [hzeq] at hDz
          rw [hsumD] at ih1 ⊢
          nlinarith

-- (Internal helper, not a book item.)
lemma aux_abel_pos {X : Finset ℝ} {g q : ℝ → ℝ} (hg : StrictMonoOn g X)
    (hD : ∀ t, auxDsum X q t ≤ 0) (htot : ∑ x ∈ X, q x = 0) (hneg : ∃ t, auxDsum X q t < 0) :
    0 < ∑ x ∈ X, g x * q x := by
  classical
  obtain ⟨t, ht⟩ := hneg
  have hne : (X.filter (· ≤ t)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    unfold auxDsum at ht; rw [h, Finset.sum_empty] at ht; exact lt_irrefl _ ht
  have hXne : X.Nonempty := hne.mono (Finset.filter_subset _ _)
  set M := X.max' hXne with hMdef
  set z := (X.filter (· ≤ t)).max' hne with hzdef
  have hzX : z ∈ X := (Finset.mem_filter.mp ((X.filter (· ≤ t)).max'_mem hne)).1
  have hzt : z ≤ t := (Finset.mem_filter.mp ((X.filter (· ≤ t)).max'_mem hne)).2
  have hDz : auxDsum X q z = auxDsum X q t := by
    unfold auxDsum
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxz⟩; exact ⟨hx, hxz.trans hzt⟩
    · rintro ⟨hx, hxt⟩; exact ⟨hx, (X.filter (· ≤ t)).le_max' x (Finset.mem_filter.mpr ⟨hx, hxt⟩)⟩
  have hleM : ∀ x ∈ X, x ≤ M := fun x hx => X.le_max' x hx
  have hzM : z < M := by
    rcases (hleM z hzX).lt_or_eq with h | h
    · exact h
    · exfalso
      have : auxDsum X q M = 0 := by rw [← aux_sum_eq_auxDsum_of_le q hleM, htot]
      rw [← h, hDz] at this; linarith
  obtain ⟨-, h2⟩ := aux_abel_induction g q X M hleM (X.max'_mem hXne) hg.monotoneOn
    (fun z _ => hD z)
  have := h2 hg ⟨z, hzX, hzM, by rw [hDz]; exact ht⟩
  rw [htot, mul_zero] at this
  exact this

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] {M : SignalModel Y} {S : Finset (ℝ × Y)} {a : ℝ}
  {s : ℝ → ℝ}

-- (Internal helper, not a book item.)
lemma aux_dominates_of_caseA (H : AuxFiniteSetup M S a) (hint : a ∈ interior M.A)
    (hband : M.StrictlyInsideBand s) (hU : M.AgentMarginalUtilityNonneg)
    (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a)
    {η : ℝ × Y → ℝ} (h1 : auxPhi M S η a = 0) (h2 : auxPhi' M S η a = 0)
    (h3 : auxPsi M S s η a = -1) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  set K3 := auxPsi M S s (fun _ => (1 : ℝ)) a with hK3
  set δ : ℝ := 1 / (2 * (|K3| + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδK : δ * K3 ≤ 1 / 2 := by
    have h0 : δ * K3 ≤ δ * |K3| := mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le
    have h1' : δ * |K3| ≤ 1 / 2 := by
      rw [hδdef, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
    linarith
  set η' : ℝ × Y → ℝ := fun p => η p + (fun _ => δ) p with hη'
  have hPsi' : auxPsi M S s η' a ≤ -1 / 2 := by
    rw [hη', auxPsi_add, h3]
    have : auxPsi M S s (fun _ => δ) a = δ * K3 := by
      rw [hK3, ← auxPsi_smul]; simp
    rw [this]; linarith
  have hPhi' : ∀ b ∈ M.A, auxPhi M S η' b = auxPhi M S η b + δ := by
    intro b hb; rw [hη', auxPhi_add, auxPhi_const H δ hb]
  obtain ⟨C, rT, hrT, hT⟩ := auxPhi_taylor H hint η
  have hTa : ∀ b, |b - a| ≤ rT → |auxPhi M S η b| ≤ C * (b - a) ^ 2 := by
    intro b hb; have := hT b hb; rw [h1, h2, zero_mul, sub_zero, sub_zero] at this; exact this
  obtain ⟨k, hk, rq, hrq, hq⟩ := hquad
  set ε0 := min rT rq with hε0
  obtain ⟨δ0, hδ0, hsep0⟩ := hsep ε0 (lt_min hrT hrq)
  set B := ∑ p ∈ S, |η p| with hB
  have hBnn : 0 ≤ B := Finset.sum_nonneg (fun p _ => abs_nonneg _)
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      (M.InClass (auxPert H.std S s η' θ) ∧
        (∀ b ∈ M.A, M.agentEU (auxPert H.std S s η' θ) b =
          M.agentEU (payoffOnly s) b + θ * auxPhi M S η' b) ∧
        (∀ b ∈ M.A, |M.principalEU (auxPert H.std S s η' θ) b - M.principalEU (payoffOnly s) b +
          θ * auxPsi M S s η' b| ≤ 1 / 4 * |θ|) ∧
        θ < k / (|C| + 1) ∧ θ < δ0 / (B + 1)) ∧ θ ∈ Ioi 0 := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact (auxPert_inClass H hband hU η').and ((auxPert_agentEU H hband hU η').and
      ((auxPert_principalEU H hband hU η' (by norm_num : (0 : ℝ) < 1 / 4)).and
        ((eventually_lt_nhds (by positivity : (0 : ℝ) < k / (|C| + 1))).and
          (eventually_lt_nhds (by positivity : (0 : ℝ) < δ0 / (B + 1))))))
  obtain ⟨θ, ⟨hθc, hθa, hθp, hθk, hθB⟩, hθpos⟩ := hev.exists
  have hθpos' : 0 < θ := hθpos
  have hθk' : θ * (|C| + 1) ≤ k := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < |C| + 1)).1 hθk; linarith
  have hθB' : θ * (B + 1) ≤ δ0 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < B + 1)).1 hθB; linarith
  refine ⟨auxPert H.std S s η' θ, a, hθc, H.integrable _, ⟨H.haA, ?_⟩, ?_, ?_⟩
  · intro b hb
    rw [hθa b hb, hθa a H.haA, hPhi' b hb, hPhi' a H.haA, h1]
    have key : M.agentEU (payoffOnly s) b + θ * auxPhi M S η b ≤ M.agentEU (payoffOnly s) a := by
      by_cases hba : |b - a| ≤ ε0
      · have hb1 : |b - a| ≤ rT := hba.trans (min_le_left _ _)
        have hb2 : |b - a| ≤ rq := hba.trans (min_le_right _ _)
        have hqb := hq b hb hb2
        have hPb := hTa b hb1
        have : θ * auxPhi M S η b ≤ k * (b - a) ^ 2 := by
          calc θ * auxPhi M S η b ≤ θ * |auxPhi M S η b| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hθpos'.le
            _ ≤ θ * (C * (b - a) ^ 2) := mul_le_mul_of_nonneg_left hPb hθpos'.le
            _ ≤ θ * ((|C| + 1) * (b - a) ^ 2) := by
                apply mul_le_mul_of_nonneg_left _ hθpos'.le
                apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
                linarith [le_abs_self C]
            _ = θ * (|C| + 1) * (b - a) ^ 2 := by ring
            _ ≤ k * (b - a) ^ 2 := mul_le_mul_of_nonneg_right hθk' (sq_nonneg _)
        linarith
      · have hsepb := hsep0 b hb (le_of_lt (not_le.mp hba))
        have : θ * auxPhi M S η b ≤ δ0 := by
          calc θ * auxPhi M S η b ≤ θ * |auxPhi M S η b| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hθpos'.le
            _ ≤ θ * B := mul_le_mul_of_nonneg_left (auxPhi_abs_le H η hb) hθpos'.le
            _ ≤ θ * (B + 1) := by nlinarith
            _ ≤ δ0 := hθB'
        linarith
    nlinarith
  · have hp := hθp a H.haA
    rw [abs_of_pos hθpos'] at hp
    have hlow := neg_abs_le (M.principalEU (auxPert H.std S s η' θ) a -
      M.principalEU (payoffOnly s) a + θ * auxPsi M S s η' a)
    have : θ * auxPsi M S s η' a ≤ θ * (-1 / 2) := mul_le_mul_of_nonneg_left hPsi' hθpos'.le
    linarith
  · rw [hθa a H.haA, hPhi' a H.haA, h1]
    nlinarith

-- (Internal helper, not a book item.)
lemma aux_sum_eq_sum_auxAtoms (φ : ℝ × Y → ℝ) :
    ∑ p ∈ S, auxWt M p * φ p = ∑ p ∈ auxAtoms M S, auxWt M p * φ p := by
  refine (Finset.sum_subset (Finset.filter_subset _ _) (fun p hp hna => ?_)).symm
  rw [auxWt_eq_zero_of_notMem_auxAtoms hp hna, zero_mul]

-- (Internal helper, not a book item.)
lemma aux_principal_rate (H : AuxFiniteSetup M S a) (hint : a ∈ interior M.A)
    (hband : M.StrictlyInsideBand s) (hU : M.AgentMarginalUtilityNonneg)
    (hG : M.PrincipalMarginalUtilityPos) (hFa : M.FaNonpos) (hFa' : M.FaNegSomewhere)
    {α : ℝ} (hC : ∀ p ∈ auxAtoms M S, auxMrs M s p = α) :
    HasDerivAt (M.principalEU (payoffOnly s))
        (∑ p ∈ S, auxWt M p * (M.G (p.1 - s p.1) * M.fa p.1 p.2 a)) a ∧
      0 < ∑ p ∈ S, auxWt M p * (M.G (p.1 - s p.1) * M.fa p.1 p.2 a) := by
  classical
  have hAn := mem_interior_iff_mem_nhds.1 hint
  have hderW : HasDerivWithinAt (M.principalEU (payoffOnly s))
      (∑ p ∈ S, auxWt M p * (M.G (p.1 - s p.1) * M.fa p.1 p.2 a)) M.A a := by
    have : HasDerivWithinAt (fun b => ∑ p ∈ S, auxWt M p * (M.G (p.1 - s p.1) * M.f p.1 p.2 b))
        (∑ p ∈ S, auxWt M p * (M.G (p.1 - s p.1) * M.fa p.1 p.2 a)) M.A a := by
      apply HasDerivWithinAt.fun_sum; intro p _
      exact (((H.std.derivs_wellDefined a H.haA).2 p.1 p.2).1.const_mul _).const_mul _
    refine this.congr_of_mem (fun b _ => ?_) H.haA
    rw [H.principalEU_eq]; rfl
  refine ⟨hderW.hasDerivAt hAn, ?_⟩
  set T := auxAtoms M S with hT
  set X : Finset ℝ := T.image Prod.fst with hX
  set q : ℝ → ℝ := fun x => ∑ p ∈ T.filter (fun p => p.1 = x), auxWt M p * M.fa p.1 p.2 a with hq
  set g : ℝ → ℝ := fun x => M.G (x - s x) with hg
  have hfib : ∀ φ : ℝ × Y → ℝ, ∑ p ∈ T, φ p = ∑ x ∈ X, ∑ p ∈ T.filter (fun p => p.1 = x), φ p :=
    fun φ => (Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := X)
      (fun p hp => Finset.mem_image_of_mem _ hp) φ).symm
  have hDform : ∀ t,
      ∑ p ∈ S, auxWt M p * (if p.1 ≤ t then M.fa p.1 p.2 a else 0) = auxDsum X q t := by
    intro t
    rw [aux_sum_eq_sum_auxAtoms, hfib]
    unfold auxDsum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    by_cases hxt : x ≤ t
    · rw [if_pos hxt, hq]; simp only
      apply Finset.sum_congr rfl; intro p hp
      rw [(Finset.mem_filter.mp hp).2, if_pos hxt]
    · rw [if_neg hxt]
      apply Finset.sum_eq_zero; intro p hp
      rw [(Finset.mem_filter.mp hp).2, if_neg hxt, mul_zero]
  have hDder : ∀ t, HasDerivWithinAt (fun b => M.payoffDist t b)
      (∑ p ∈ S, auxWt M p * (if p.1 ≤ t then M.fa p.1 p.2 a else 0)) M.A a := by
    intro t
    have : HasDerivWithinAt (fun b => ∑ p ∈ S, auxWt M p * (if p.1 ≤ t then M.f p.1 p.2 b else 0))
        (∑ p ∈ S, auxWt M p * (if p.1 ≤ t then M.fa p.1 p.2 a else 0)) M.A a := by
      apply HasDerivWithinAt.fun_sum; intro p _
      by_cases hpt : p.1 ≤ t
      · simp only [if_pos hpt]
        exact ((H.std.derivs_wellDefined a H.haA).2 p.1 p.2).1.const_mul _
      · simp only [if_neg hpt, mul_zero]; exact hasDerivWithinAt_const _ _ _
    exact this.congr_of_mem (fun b _ => H.payoffDist_eq t b) H.haA
  have hU' := uniqueDiffWithinAt_of_mem_nhds (𝕜 := ℝ) hAn
  have hDle : ∀ t, auxDsum X q t ≤ 0 := by
    intro t
    obtain ⟨D, hD, hD0⟩ := hFa a H.haA t
    rw [← hDform, hU'.eq_deriv _ (hDder t) hD]; exact hD0
  have hDneg : ∃ t, auxDsum X q t < 0 := by
    obtain ⟨t, D, hD, hD0⟩ := hFa' a H.haA
    exact ⟨t, by rw [← hDform, hU'.eq_deriv _ (hDder t) hD]; exact hD0⟩
  have htot : ∑ x ∈ X, q x = 0 := by
    have h0 := aux_sum_auxWt_fa_eq_zero H hint
    rw [aux_sum_eq_sum_auxAtoms (fun p => M.fa p.1 p.2 a), hfib] at h0
    exact h0
  have hatomX : ∀ x ∈ X, ∃ p ∈ T, p.1 = x := by
    intro x hx; obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx; exact ⟨p, hp, hpx⟩
  have hgmono : StrictMonoOn g X := by
    intro x hx y hy hxy
    obtain ⟨p, hp, hpx⟩ := hatomX x hx
    obtain ⟨r, hr, hry⟩ := hatomX y hy
    have hbp := aux_band_at H hband hp
    have hbr := aux_band_at H hband hr
    have hUp := aux_deriv_U_pos_at H hband hU hp
    have hUr := aux_deriv_U_pos_at H hband hU hr
    have hGr : ∀ τ ∈ Icc M.c (M.d + r.1), 0 < deriv M.G (r.1 - τ) :=
      (H.ae_iff _).1 hG r (mem_auxAtoms.1 hr).1 (mem_auxAtoms.1 hr).2
    have hGp : ∀ τ ∈ Icc M.c (M.d + p.1), 0 < deriv M.G (p.1 - τ) :=
      (H.ae_iff _).1 hG p (mem_auxAtoms.1 hp).1 (mem_auxAtoms.1 hp).2
    have hmp := hC p hp
    have hmr := hC r hr
    unfold auxMrs at hmp hmr
    rw [hpx] at hbp hUp hmp hGp
    rw [hry] at hbr hUr hmr hGr
    have hGpx : deriv M.G (x - s x) = α * deriv M.U (s x) := by
      field_simp at hmp; linarith
    have hGry : deriv M.G (y - s y) = α * deriv M.U (s y) := by
      field_simp at hmr; linarith
    have hα : 0 < α := by
      have := hGp (s x) ⟨hbp.1.le, hbp.2.le⟩
      rw [hGpx] at this; exact pos_of_mul_pos_left this hUp.le
    have hkey : x - s x < y - s y := by
      by_contra hcon
      push Not at hcon
      have h1 : deriv M.G (x - s x) ≤ deriv M.G (y - s y) := aux_antitone_deriv_G H.std hcon
      rw [hGpx, hGry] at h1
      have h2 : deriv M.U (s x) ≤ deriv M.U (s y) := le_of_mul_le_mul_left h1 hα
      have h3 : s y ≤ s x := by
        by_contra h; push Not at h; exact absurd h2 (not_le.mpr (aux_strictAnti_deriv_U H.std h))
      linarith
    have hGmono := aux_strictMonoOn_G H.std (lo := -M.d) (hi := y - M.c)
      (fun z hz => by
        have := hGr (y - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
        simpa using this)
    exact hGmono ⟨by linarith [hbp.2], by linarith [hbr.1]⟩
      ⟨by linarith [hbr.2], by linarith [hbr.1]⟩ hkey
  have hPform : ∑ p ∈ S, auxWt M p * (M.G (p.1 - s p.1) * M.fa p.1 p.2 a) = ∑ x ∈ X, g x * q x := by
    rw [aux_sum_eq_sum_auxAtoms (fun p => M.G (p.1 - s p.1) * M.fa p.1 p.2 a), hfib]
    apply Finset.sum_congr rfl; intro x _
    rw [hq, hg]; simp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p hp
    rw [(Finset.mem_filter.mp hp).2]; ring
  rw [hPform]
  exact aux_abel_pos hgmono hDle htot hDneg

-- (Internal helper, not a book item.)
lemma auxPsi_eq_of_auxMrs {α : ℝ} (hC : ∀ p ∈ auxAtoms M S, auxMrs M s p = α)
    (η : ℝ × Y → ℝ) (b : ℝ) : auxPsi M S s η b = α * auxPhi M S η b := by
  unfold auxPsi auxPhi
  rw [aux_sum_eq_sum_auxAtoms (fun p => auxMrs M s p * η p * M.f p.1 p.2 b),
    aux_sum_eq_sum_auxAtoms (fun p => η p * M.f p.1 p.2 b), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p hp
  rw [hC p hp]; ring

-- (Internal helper, not a book item.)
lemma aux_continuousOn_agentEU (H : AuxFiniteSetup M S a) (hV : M.MarginalDisutilityPos)
    (σ : ℝ → Y → ℝ) : ContinuousOn (M.agentEU σ) M.A := by
  have hc : ContinuousOn (fun b => ∑ p ∈ S, auxWt M p * (M.U (σ p.1 p.2) * M.f p.1 p.2 b) - M.V b)
      M.A := by
    apply ContinuousOn.sub
    · apply continuousOn_finsetSum; intro p _
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.mul continuousOn_const
      intro b hb
      exact ((H.std.derivs_wellDefined b hb).2 p.1 p.2).1.continuousWithinAt
    · intro b hb; exact (hV b hb).1.continuousWithinAt
  exact hc.congr (fun b hb => H.agentEU_eq σ hb)

-- (Internal helper, not a book item.)
lemma aux_dominates_of_caseC (H : AuxFiniteSetup M S a) (hint : a ∈ interior M.A)
    (hV : M.MarginalDisutilityPos)
    (hband : M.StrictlyInsideBand s) (hU : M.AgentMarginalUtilityNonneg)
    (hG : M.PrincipalMarginalUtilityPos) (hFa : M.FaNonpos) (hFa' : M.FaNegSomewhere)
    (hsep : M.AgentChoiceWellSeparated s a) (hquad : M.AgentChoiceQuadraticGrowth s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    {α : ℝ} (hC : ∀ p ∈ auxAtoms M S, auxMrs M s p = α)
    {η : ℝ × Y → ℝ} (h1 : auxPhi M S η a = 0) (h2 : auxPhi' M S η a = 1) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  classical
  have hT : (auxAtoms M S).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have := H.sum_wf H.haA
    rw [aux_sum_eq_sum_auxAtoms (fun p => M.f p.1 p.2 a), hne, Finset.sum_empty] at this
    exact zero_ne_one this
  have hα : 0 < α := by
    obtain ⟨p, hp⟩ := hT
    have hb := aux_band_at H hband hp
    have hUp := aux_deriv_U_pos_at H hband hU hp
    have hGp := (H.ae_iff _).1 hG p (mem_auxAtoms.1 hp).1 (mem_auxAtoms.1 hp).2 (s p.1)
      ⟨hb.1.le, hb.2.le⟩
    rw [← hC p hp]; unfold auxMrs; exact div_pos hGp hUp
  obtain ⟨hPder, hPpos⟩ := aux_principal_rate H hint hband hU hG hFa hFa' hC
  set P' := ∑ p ∈ S, auxWt M p * (M.G (p.1 - s p.1) * M.fa p.1 p.2 a) with hP'
  obtain ⟨r₄, hr₄, hr₄'⟩ := Metric.eventually_nhds_iff.1 (hPder.isLittleO.def (half_pos hPpos))
  have hPrate : ∀ b, a ≤ b → b - a < r₄ →
      M.principalEU (payoffOnly s) a + P' / 2 * (b - a) ≤ M.principalEU (payoffOnly s) b := by
    intro b hab hbr
    have := hr₄' (show dist b a < r₄ by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; exact hbr)
    simp only [Real.norm_eq_abs, smul_eq_mul] at this
    rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
    have h' := neg_abs_le (M.principalEU (payoffOnly s) b - M.principalEU (payoffOnly s) a -
      (b - a) * P')
    nlinarith
  obtain ⟨C, rT, hrT, hTay⟩ := auxPhi_taylor H hint η
  have hTa : ∀ b, |b - a| ≤ rT → |auxPhi M S η b - (b - a)| ≤ |C| * (b - a) ^ 2 := by
    intro b hb
    have := hTay b hb
    rw [h1, h2, one_mul, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
  obtain ⟨k, hk, rq, hrq, hq⟩ := hquad
  obtain ⟨K, hK, rl, hrl, hql⟩ := hquadlb
  obtain ⟨r₀, hr₀, hnhds⟩ := aux_mem_nhds_of_mem_interior hint
  set ρ := min (min rT rq) (min rl (min (r₀ / 2) (r₄ / 2))) with hρ
  have hρpos : 0 < ρ := lt_min (lt_min hrT hrq) (lt_min hrl (lt_min (by linarith) (by linarith)))
  have hρT : ρ ≤ rT := (min_le_left _ _).trans (min_le_left _ _)
  have hρq : ρ ≤ rq := (min_le_left _ _).trans (min_le_right _ _)
  have hρl : ρ ≤ rl := (min_le_right _ _).trans (min_le_left _ _)
  have hρ0 : ρ < r₀ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))) (by linarith)
  have hρ4 : ρ < r₄ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _))) (by linarith)
  have hKsub : Icc (a - ρ) (a + ρ) ⊆ M.A := by
    intro b hb
    have : |b - a| < r₀ := by
      rw [abs_lt]; constructor <;> linarith [hb.1, hb.2]
    exact mem_of_mem_nhds (hnhds b this)
  obtain ⟨δ0, hδ0, hsep0⟩ := hsep ρ hρpos
  set B := ∑ p ∈ S, |η p| with hB
  have hBnn : 0 ≤ B := Finset.sum_nonneg (fun p _ => abs_nonneg _)
  set ε1 := P' / (64 * K) with hε1
  have hε1pos : 0 < ε1 := by positivity
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      (M.InClass (auxPert H.std S s η θ) ∧
        (∀ b ∈ M.A, M.agentEU (auxPert H.std S s η θ) b =
          M.agentEU (payoffOnly s) b + θ * auxPhi M S η b) ∧
        (∀ b ∈ M.A, |M.principalEU (auxPert H.std S s η θ) b - M.principalEU (payoffOnly s) b +
          θ * auxPsi M S s η b| ≤ ε1 * |θ|) ∧
        θ < δ0 / (B + 1) ∧ θ < k / (2 * (|C| + 1)) ∧ θ < K / (|C| + 1) ∧ θ < 4 * K * ρ ∧
        θ < P' / (8 * α)) ∧ θ ∈ Ioi 0 := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact (auxPert_inClass H hband hU η).and ((auxPert_agentEU H hband hU η).and
      ((auxPert_principalEU H hband hU η hε1pos).and
        ((eventually_lt_nhds (by positivity : (0 : ℝ) < δ0 / (B + 1))).and
        ((eventually_lt_nhds (by positivity : (0 : ℝ) < k / (2 * (|C| + 1)))).and
        ((eventually_lt_nhds (by positivity : (0 : ℝ) < K / (|C| + 1))).and
        ((eventually_lt_nhds (by positivity : (0 : ℝ) < 4 * K * ρ)).and
          (eventually_lt_nhds (by positivity : (0 : ℝ) < P' / (8 * α)))))))))
  obtain ⟨θ, ⟨hθc, hθa, hθp, hθB, hθk, hθK, hθρ, hθα⟩, hθpos⟩ := hev.exists
  have hθ : 0 < θ := hθpos
  have hθB' : θ * B < δ0 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < B + 1)).1 hθB; nlinarith
  have hθk' : θ * |C| ≤ k / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|C| + 1))).1 hθk; nlinarith
  have hθK' : θ * |C| ≤ K := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < |C| + 1)).1 hθK; nlinarith
  have hθα' : 2 * α * θ ≤ P' / 4 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * α)).1 hθα; nlinarith
  set σ := auxPert H.std S s η θ with hσ
  set W := M.agentEU σ with hW
  have hcont : ContinuousOn W (Icc (a - ρ) (a + ρ)) :=
    (aux_continuousOn_agentEU H hV σ).mono hKsub
  obtain ⟨a', ha'K, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a, ⟨by linarith, by linarith⟩⟩ hcont
  have ha'A : a' ∈ M.A := hKsub ha'K
  have hWa : W a = M.agentEU (payoffOnly s) a := by
    rw [hθa a H.haA, h1, mul_zero, add_zero]
  have hargmax : Rubinstein.Lecture03.IsArgmax W M.A a' := by
    refine ⟨ha'A, fun b hb => ?_⟩
    by_cases hbK : b ∈ Icc (a - ρ) (a + ρ)
    · exact hmax hbK
    · have hfar : ρ ≤ |b - a| := by
        by_contra hc; push Not at hc
        apply hbK; rw [abs_lt] at hc; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      have h1' := hsep0 b hb hfar
      have h2' : θ * auxPhi M S η b ≤ θ * B :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (auxPhi_abs_le H η hb)) hθ.le
      have h3' : W b = M.agentEU (payoffOnly s) b + θ * auxPhi M S η b := hθa b hb
      have h4' : W a ≤ W a' := hmax ⟨by linarith, by linarith⟩
      linarith
  set h := θ / (4 * K) with hh
  have hhpos : 0 < h := by positivity
  have hhρ : h ≤ ρ := by rw [hh, div_le_iff₀ (by positivity)]; linarith
  have hahK : a + h ∈ Icc (a - ρ) (a + ρ) := ⟨by linarith, by linarith⟩
  have hWah : M.agentEU (payoffOnly s) a + θ ^ 2 / (8 * K) ≤ W (a + h) := by
    have hah1 : |a + h - a| ≤ rl := by
      rw [add_sub_cancel_left, abs_of_pos hhpos]; exact hhρ.trans hρl
    have hah2 : |a + h - a| ≤ rT := by
      rw [add_sub_cancel_left, abs_of_pos hhpos]; exact hhρ.trans hρT
    have hql' := hql (a + h) (hKsub hahK) hah1
    have hTah := hTa (a + h) hah2
    rw [add_sub_cancel_left] at hql' hTah
    have hPhi_lo : h - |C| * h ^ 2 ≤ auxPhi M S η (a + h) := by
      have := neg_abs_le (auxPhi M S η (a + h) - h); linarith
    rw [hθa (a + h) (hKsub hahK)]
    have e1 : θ * (h - |C| * h ^ 2) = θ ^ 2 / (4 * K) - θ * |C| * (θ ^ 2 / (16 * K ^ 2)) := by
      rw [hh]; field_simp; ring
    have e2 : K * h ^ 2 = θ ^ 2 / (16 * K) := by rw [hh]; field_simp; ring
    have e3 : θ * |C| * (θ ^ 2 / (16 * K ^ 2)) ≤ K * (θ ^ 2 / (16 * K ^ 2)) :=
      mul_le_mul_of_nonneg_right hθK' (by positivity)
    have e4 : K * (θ ^ 2 / (16 * K ^ 2)) = θ ^ 2 / (16 * K) := by field_simp
    have e5 : θ * (h - |C| * h ^ 2) ≤ θ * auxPhi M S η (a + h) :=
      mul_le_mul_of_nonneg_left hPhi_lo hθ.le
    have e6 : θ ^ 2 / (8 * K) = θ ^ 2 / (4 * K) - θ ^ 2 / (16 * K) - θ ^ 2 / (16 * K) := by
      field_simp; ring
    linarith
  have hWa' : M.agentEU (payoffOnly s) a + θ ^ 2 / (8 * K) ≤ W a' := hWah.trans (hmax hahK)
  set e := a' - a with he
  have heρ : |e| ≤ ρ := by rw [he, abs_le]; constructor <;> linarith [ha'K.1, ha'K.2]
  have hupper : W a' ≤ M.agentEU (payoffOnly s) a + θ * e - k / 2 * e ^ 2 := by
    have hq' := hq a' ha'A (heρ.trans hρq)
    have hTa' := hTa a' (heρ.trans hρT)
    have hPhi_hi : auxPhi M S η a' ≤ e + |C| * e ^ 2 := by
      have := le_abs_self (auxPhi M S η a' - (a' - a)); rw [← he] at hTa' this; linarith
    rw [hθa a' ha'A]
    have h1' : θ * auxPhi M S η a' ≤ θ * e + θ * |C| * e ^ 2 := by
      calc θ * auxPhi M S η a' ≤ θ * (e + |C| * e ^ 2) := mul_le_mul_of_nonneg_left hPhi_hi hθ.le
        _ = θ * e + θ * |C| * e ^ 2 := by ring
    have h2' : θ * |C| * e ^ 2 ≤ k / 2 * e ^ 2 := mul_le_mul_of_nonneg_right hθk' (sq_nonneg _)
    rw [← he] at hq'
    linarith
  have hcomb : θ ^ 2 / (8 * K) + k / 2 * e ^ 2 ≤ θ * e := by linarith
  have hk2 : 0 ≤ k / 2 * e ^ 2 := mul_nonneg (by positivity) (sq_nonneg e)
  have hθ2 : 0 ≤ θ ^ 2 / (8 * K) := by positivity
  have he_lo : θ / (8 * K) ≤ e := by
    have h0 : θ ^ 2 / (8 * K) ≤ θ * e := by linarith
    have : θ * (θ / (8 * K)) ≤ θ * e := by
      calc θ * (θ / (8 * K)) = θ ^ 2 / (8 * K) := by ring
        _ ≤ θ * e := h0
    exact le_of_mul_le_mul_left this hθ
  have hepos : 0 < e := lt_of_lt_of_le (by positivity) he_lo
  have he_hi : e ≤ 2 * θ / k := by
    have h0 : k / 2 * e ^ 2 ≤ θ * e := by linarith
    have h' : k / 2 * e ≤ θ := by
      have : e * (k / 2 * e) ≤ e * θ := by
        calc e * (k / 2 * e) = k / 2 * e ^ 2 := by ring
          _ ≤ θ * e := h0
          _ = e * θ := by ring
      exact le_of_mul_le_mul_left this hepos
    rw [le_div_iff₀ hk]; linarith
  refine ⟨σ, a', hθc, H.integrable _, hargmax, ?_, ?_⟩
  · have hp := hθp a' ha'A
    rw [abs_of_pos hθ, auxPsi_eq_of_auxMrs hC] at hp
    have hlow := neg_abs_le (M.principalEU σ a' - M.principalEU (payoffOnly s) a' +
      θ * (α * auxPhi M S η a'))
    have hA1 : M.principalEU (payoffOnly s) a' - θ * (α * auxPhi M S η a') - ε1 * θ ≤
        M.principalEU σ a' := by linarith
    have hTa' := hTa a' (heρ.trans hρT)
    have hCe : |C| * e ≤ 1 := by
      calc |C| * e ≤ |C| * (2 * θ / k) := mul_le_mul_of_nonneg_left he_hi (abs_nonneg _)
        _ = 2 * (θ * |C|) / k := by ring
        _ ≤ 2 * (k / 2) / k := by gcongr
        _ = 1 := by field_simp
    have hCe2 : |C| * e ^ 2 ≤ e := by
      calc |C| * e ^ 2 = (|C| * e) * e := by ring
        _ ≤ 1 * e := mul_le_mul_of_nonneg_right hCe hepos.le
        _ = e := one_mul e
    have hPhi_hi : auxPhi M S η a' ≤ 2 * e := by
      have := le_abs_self (auxPhi M S η a' - (a' - a)); rw [← he] at hTa' this; linarith
    have hA2 : θ * (α * auxPhi M S η a') ≤ (2 * α * θ) * e := by
      calc θ * (α * auxPhi M S η a') ≤ θ * (α * (2 * e)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPhi_hi hα.le) hθ.le
        _ = (2 * α * θ) * e := by ring
    have hA3 : (2 * α * θ) * e ≤ P' / 4 * e := mul_le_mul_of_nonneg_right hθα' hepos.le
    have ha'lt : a' - a < r₄ := lt_of_le_of_lt ((le_abs_self e).trans heρ) hρ4
    have hrate := hPrate a' (by linarith) ha'lt
    rw [← he] at hrate
    have hA4 : P' / 4 * (θ / (8 * K)) ≤ P' / 4 * e :=
      mul_le_mul_of_nonneg_left he_lo (by positivity)
    have hA5 : ε1 * θ < P' / 4 * (θ / (8 * K)) := by
      have e7 : P' / 4 * (θ / (8 * K)) - ε1 * θ = P' * θ / (64 * K) := by
        rw [hε1]; field_simp; ring
      have : 0 < P' * θ / (64 * K) := by positivity
      linarith
    linarith
  · have : 0 < θ ^ 2 / (8 * K) := by positivity
    linarith

end SignalModel

end Papers.Holmstrom1979
