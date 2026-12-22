/-
Holmström (1979), "Moral Hazard and Observability": *Proposition 3.*, printed p. 84; *Proof:*,
printed pp. 85–86. Full reference: `papers/README.md`.
-/
import Papers.Holmstrom1979.FiniteSignalModel
import Papers.Holmstrom1979.Informativeness

open MeasureTheory Set

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] {M : SignalModel Y} {S : Finset (ℝ × Y)} {a : ℝ}

-- (Internal helper, not a book item.)
lemma aux_not_dominates_of_noninformative (H : AuxFiniteSetup M S a) {s : ℝ → ℝ}
    (hsb : M.IsSecondBest s a) (hU : M.AgentMarginalUtilityNonneg)
    (hG : M.PrincipalMarginalUtilityPos)
    (hni : IsNoninformative M.A M.ν M.f) :
    ¬ ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  classical
  rintro ⟨σ, a', hσ, -, hargmax, hP, hW⟩
  have ha'A : a' ∈ M.A := hargmax.1
  obtain ⟨g, h, hgh⟩ := hni
  have hfac : ∀ b ∈ M.A, ∀ p ∈ S, 0 < auxWt M p → M.f p.1 p.2 b = g p.1 p.2 * h p.1 b :=
    fun b hb => (H.ae_iff _).1 (hgh b hb)
  have hσc := (H.inClass_iff σ).1 hσ
  have hUa := (H.ae_iff _).1 hU
  have hGa := (H.ae_iff _).1 hG
  set Sx : ℝ → Finset (ℝ × Y) := fun x => S.filter (fun p => p.1 = x) with hSx
  set φ : ℝ × Y → ℝ := fun p => auxWt M p * M.f p.1 p.2 a' with hφ
  have hφnn : ∀ p ∈ S, 0 ≤ φ p := fun p hp => H.wf_nonneg hp ha'A
  set F : ℝ → ℝ := fun x => ∑ p ∈ Sx x, φ p with hF
  set N : ℝ → ℝ := fun x => ∑ p ∈ Sx x, φ p * M.U (σ p.1 p.2) with hN
  have hatom : ∀ x, 0 < F x → ∃ q ∈ S, q.1 = x ∧ 0 < auxWt M q ∧ 0 < φ q := by
    intro x hx
    obtain ⟨q, hq, hqpos⟩ : ∃ q ∈ Sx x, 0 < φ q :=
      Finset.exists_lt_of_sum_lt (by simpa using hx)
    have hq' := Finset.mem_filter.mp hq
    refine ⟨q, hq'.1, hq'.2, ?_, hqpos⟩
    rcases (auxWt_nonneg (M := M) q).lt_or_eq with hw | hw
    · exact hw
    · exfalso; simp only [hφ, ← hw, zero_mul, lt_irrefl] at hqpos
  have hex : ∀ x, ∃ τ : ℝ, 0 < F x → τ ∈ Icc M.c (M.d + x) ∧ M.U τ * F x = N x := by
    intro x
    by_cases hx : 0 < F x
    · obtain ⟨q, hqS, hqx, hqw, -⟩ := hatom x hx
      have hU' : ∀ t ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U t := by
        intro t ht; have := hUa q hqS hqw t; rw [hqx] at this; exact this ht
      have hmono := aux_strictMonoOn_U H.std hU'
      have hcd : M.c ≤ M.d + x := by
        have := hσc q hqS hqw; rw [hqx] at this; exact this.1.trans this.2
      have hbnd : ∀ p ∈ Sx x, φ p * M.U M.c ≤ φ p * M.U (σ p.1 p.2) ∧
          φ p * M.U (σ p.1 p.2) ≤ φ p * M.U (M.d + x) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        rcases (auxWt_nonneg (M := M) p).lt_or_eq with hw | hw
        · have hmem := hσc p hp'.1 hw
          rw [show M.d + p.1 = M.d + x from by rw [hp'.2]] at hmem
          have h1 := hmono.monotoneOn ⟨le_rfl, hcd⟩ hmem hmem.1
          have h2 := hmono.monotoneOn hmem ⟨hcd, le_rfl⟩ hmem.2
          exact ⟨mul_le_mul_of_nonneg_left h1 (hφnn p hp'.1),
            mul_le_mul_of_nonneg_left h2 (hφnn p hp'.1)⟩
        · simp [hφ, ← hw]
      have hlo : M.U M.c * F x ≤ N x := by
        rw [hF, Finset.mul_sum]; apply Finset.sum_le_sum; intro p hp
        rw [mul_comm]; exact (hbnd p hp).1
      have hhi : N x ≤ M.U (M.d + x) * F x := by
        rw [hF, Finset.mul_sum]; apply Finset.sum_le_sum; intro p hp
        rw [mul_comm (M.U (M.d + x))]; exact (hbnd p hp).2
      have hmem : N x / F x ∈ Icc (M.U M.c) (M.U (M.d + x)) :=
        ⟨(le_div_iff₀ hx).2 hlo, (div_le_iff₀ hx).2 hhi⟩
      obtain ⟨τ, hτ, hτU⟩ := intermediate_value_Icc hcd (aux_continuous_U H.std).continuousOn hmem
      refine ⟨τ, fun _ => ⟨hτ, ?_⟩⟩
      rw [hτU]; field_simp
    · exact ⟨0, fun h' => absurd h' hx⟩
  choose t ht using hex
  have hI1 : ∀ b ∈ M.A, ∀ x, ∑ p ∈ Sx x, auxWt M p * (M.U (t p.1) * M.f p.1 p.2 b) =
      ∑ p ∈ Sx x, auxWt M p * (M.U (σ p.1 p.2) * M.f p.1 p.2 b) := by
    intro b hb x
    by_cases hx : 0 < F x
    · obtain ⟨q, hqS, hqx, hqw, -⟩ := hatom x hx
      have hha' : h x a' ≠ 0 := by
        have h1 := H.f_pos hqS hqw ha'A
        rw [hfac a' ha'A q hqS hqw, hqx] at h1
        intro h0; rw [h0, mul_zero] at h1; exact lt_irrefl _ h1
      have hcross : ∀ p ∈ Sx x, auxWt M p * M.f p.1 p.2 b * h x a' =
          φ p * h x b := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        rcases (auxWt_nonneg (M := M) p).lt_or_eq with hw | hw
        · rw [hφ]; simp only
          rw [hfac b hb p hp'.1 hw, hfac a' ha'A p hp'.1 hw, hp'.2]; ring
        · simp [hφ, ← hw]
      apply mul_right_cancel₀ hha'
      have hL : (∑ p ∈ Sx x, auxWt M p * (M.U (σ p.1 p.2) * M.f p.1 p.2 b)) * h x a' =
          h x b * N x := by
        rw [Finset.sum_mul, hN, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp
        have := hcross p hp
        calc auxWt M p * (M.U (σ p.1 p.2) * M.f p.1 p.2 b) * h x a'
            = M.U (σ p.1 p.2) * (auxWt M p * M.f p.1 p.2 b * h x a') := by ring
          _ = M.U (σ p.1 p.2) * (φ p * h x b) := by rw [this]
          _ = h x b * (φ p * M.U (σ p.1 p.2)) := by ring
      have hR : (∑ p ∈ Sx x, auxWt M p * (M.U (t p.1) * M.f p.1 p.2 b)) * h x a' =
          h x b * (M.U (t x) * F x) := by
        rw [Finset.sum_mul, hF, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p hp
        have := hcross p hp
        have hp' := Finset.mem_filter.mp hp
        rw [show t p.1 = t x from by rw [hp'.2]]
        calc auxWt M p * (M.U (t x) * M.f p.1 p.2 b) * h x a'
            = M.U (t x) * (auxWt M p * M.f p.1 p.2 b * h x a') := by ring
          _ = M.U (t x) * (φ p * h x b) := by rw [this]
          _ = h x b * (M.U (t x) * φ p) := by ring
      rw [hR, hL, (ht x hx).2]
    · have hzero : ∀ p ∈ Sx x, auxWt M p = 0 := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        by_contra hw
        have hw' : 0 < auxWt M p := lt_of_le_of_ne (auxWt_nonneg p) (Ne.symm hw)
        have hpos : 0 < φ p := mul_pos hw' (H.f_pos hp'.1 hw' ha'A)
        have : 0 < F x := lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun q hq => hφnn q (Finset.mem_filter.mp hq).1) hp)
        exact hx this
      have e1 : ∑ p ∈ Sx x, auxWt M p * (M.U (t p.1) * M.f p.1 p.2 b) = 0 :=
        Finset.sum_eq_zero (fun p hp => by rw [hzero p hp, zero_mul])
      have e2 : ∑ p ∈ Sx x, auxWt M p * (M.U (σ p.1 p.2) * M.f p.1 p.2 b) = 0 :=
        Finset.sum_eq_zero (fun p hp => by rw [hzero p hp, zero_mul])
      rw [e1, e2]
  have hfib : ∀ ψ : ℝ × Y → ℝ, ∑ p ∈ S, ψ p = ∑ x ∈ S.image Prod.fst, ∑ p ∈ Sx x, ψ p := by
    intro ψ
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := S.image Prod.fst)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
  have hAgent : ∀ b ∈ M.A, M.agentEU (payoffOnly t) b = M.agentEU σ b := by
    intro b hb
    rw [H.agentEU_eq _ hb, H.agentEU_eq _ hb]
    congr 1
    rw [hfib, hfib]
    apply Finset.sum_congr rfl; intro x _
    exact hI1 b hb x
  have hI2 : ∀ x, ∑ p ∈ Sx x, auxWt M p * (M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') ≤
      ∑ p ∈ Sx x, auxWt M p * (M.G (p.1 - t p.1) * M.f p.1 p.2 a') := by
    intro x
    by_cases hx : 0 < F x
    · obtain ⟨q, hqS, hqx, hqw, -⟩ := hatom x hx
      have hU' : ∀ t ∈ Icc M.c (M.d + x), 0 ≤ deriv M.U t := by
        intro t ht; have := hUa q hqS hqw t; rw [hqx] at this; exact this ht
      have hG' : ∀ z ∈ Icc (-M.d) (x - M.c), 0 < deriv M.G z := by
        intro z hz
        have := hGa q hqS hqw (x - z)
        rw [hqx] at this
        have h2 := this ⟨by linarith [hz.2], by linarith [hz.1]⟩
        simpa using h2
      have hUmono := aux_strictMonoOn_U H.std hU'
      have hGmono := aux_strictMonoOn_G H.std hG'
      set lam : ℝ × Y → ℝ := fun p => φ p / F x with hlam
      have hlam0 : ∀ p ∈ Sx x, 0 ≤ lam p :=
        fun p hp => div_nonneg (hφnn p (Finset.mem_filter.mp hp).1) hx.le
      have hlam1 : ∑ p ∈ Sx x, lam p = 1 := by
        rw [hlam]; simp only; rw [← Finset.sum_div]; exact div_self hx.ne'
      have hσmem : ∀ p ∈ Sx x, lam p ≠ 0 → σ p.1 p.2 ∈ Icc M.c (M.d + x) := by
        intro p hp hl
        have hp' := Finset.mem_filter.mp hp
        have hw : 0 < auxWt M p := by
          rcases (auxWt_nonneg (M := M) p).lt_or_eq with hw | hw
          · exact hw
          · exfalso; apply hl; simp [hlam, hφ, ← hw]
        have := hσc p hp'.1 hw
        rw [show M.d + p.1 = M.d + x from by rw [hp'.2]] at this; exact this
      set m : ℝ := ∑ p ∈ Sx x, lam p * σ p.1 p.2 with hm
      set T := (Sx x).filter (fun p => lam p ≠ 0) with hT
      have hsumT : ∀ ψ : ℝ × Y → ℝ, ∑ p ∈ Sx x, lam p * ψ p = ∑ p ∈ T, lam p * ψ p := by
        intro ψ
        refine (Finset.sum_subset (Finset.filter_subset _ _) (fun p hp hpT => ?_)).symm
        have : lam p = 0 := by
          by_contra hl; exact hpT (Finset.mem_filter.mpr ⟨hp, hl⟩)
        rw [this, zero_mul]
      have hlam1T : ∑ p ∈ T, lam p = 1 := by
        have := hsumT (fun _ => 1); simp only [mul_one] at this; rw [← this, hlam1]
      have hmemT : ∀ p ∈ T, σ p.1 p.2 ∈ Icc M.c (M.d + x) := by
        intro p hp; have hp' := Finset.mem_filter.mp hp; exact hσmem p hp'.1 hp'.2
      have hlam0T : ∀ p ∈ T, 0 ≤ lam p := fun p hp => hlam0 p (Finset.mem_filter.mp hp).1
      have hmT : m = ∑ p ∈ T, lam p * σ p.1 p.2 := by rw [hm]; exact hsumT _
      have hmmem : m ∈ Icc M.c (M.d + x) := by
        rw [hmT]
        exact (convex_Icc _ _).sum_mem hlam0T hlam1T hmemT
      have hUt : M.U (t x) = ∑ p ∈ T, lam p * M.U (σ p.1 p.2) := by
        have h1 := (ht x hx).2
        rw [← hsumT]
        have : ∑ p ∈ Sx x, lam p * M.U (σ p.1 p.2) = N x / F x := by
          rw [hN, Finset.sum_div]; apply Finset.sum_congr rfl; intro p _; rw [hlam]; ring
        rw [this, ← h1]; field_simp
      have hJU : ∑ p ∈ T, lam p * M.U (σ p.1 p.2) ≤ M.U m := by
        have := (aux_concaveOn_U H.std).le_map_sum hlam0T hlam1T (fun p _ => mem_univ (σ p.1 p.2))
        simpa [smul_eq_mul, ← hmT] using this
      have htm : t x ≤ m := by
        have h1 : M.U (t x) ≤ M.U m := hUt ▸ hJU
        exact (hUmono.le_iff_le (ht x hx).1 hmmem).1 h1
      have hJG : ∑ p ∈ T, lam p * M.G (x - σ p.1 p.2) ≤ M.G (x - m) := by
        have := (aux_concaveOn_G H.std).le_map_sum (p := fun p => x - σ p.1 p.2) hlam0T hlam1T
          (fun p _ => mem_univ _)
        have hxm : ∑ p ∈ T, lam p * (x - σ p.1 p.2) = x - m := by
          rw [hmT]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            hlam1T, one_mul]
        simpa [smul_eq_mul, hxm] using this
      have hGm : M.G (x - m) ≤ M.G (x - t x) := by
        have hm1 : x - m ∈ Icc (-M.d) (x - M.c) := ⟨by linarith [hmmem.2], by linarith [hmmem.1]⟩
        have ht1 : x - t x ∈ Icc (-M.d) (x - M.c) :=
          ⟨by linarith [((ht x hx).1).2], by linarith [((ht x hx).1).1]⟩
        exact hGmono.monotoneOn hm1 ht1 (by linarith)
      have hLHS : ∑ p ∈ Sx x, auxWt M p * (M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') =
          F x * ∑ p ∈ T, lam p * M.G (x - σ p.1 p.2) := by
        rw [← hsumT, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp
        have hp' := Finset.mem_filter.mp hp
        rw [show M.G (p.1 - σ p.1 p.2) = M.G (x - σ p.1 p.2) from by rw [hp'.2], hlam]
        simp only [hφ]; field_simp
      have hRHS : ∑ p ∈ Sx x, auxWt M p * (M.G (p.1 - t p.1) * M.f p.1 p.2 a') =
          F x * M.G (x - t x) := by
        rw [hF, Finset.sum_mul]; apply Finset.sum_congr rfl; intro p hp
        have hp' := Finset.mem_filter.mp hp
        rw [show M.G (p.1 - t p.1) = M.G (x - t x) from by rw [hp'.2]]; simp only [hφ]; ring
      rw [hLHS, hRHS]
      exact mul_le_mul_of_nonneg_left (hJG.trans hGm) hx.le
    · have hzero : ∀ p ∈ Sx x, auxWt M p = 0 := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        by_contra hw
        have hw' : 0 < auxWt M p := lt_of_le_of_ne (auxWt_nonneg p) (Ne.symm hw)
        have hpos : 0 < φ p := mul_pos hw' (H.f_pos hp'.1 hw' ha'A)
        have : 0 < F x := lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun q hq => hφnn q (Finset.mem_filter.mp hq).1) hp)
        exact hx this
      apply le_of_eq
      have e1 : ∑ p ∈ Sx x, auxWt M p * (M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') = 0 :=
        Finset.sum_eq_zero (fun p hp => by rw [hzero p hp, zero_mul])
      have e2 : ∑ p ∈ Sx x, auxWt M p * (M.G (p.1 - t p.1) * M.f p.1 p.2 a') = 0 :=
        Finset.sum_eq_zero (fun p hp => by rw [hzero p hp, zero_mul])
      rw [e1, e2]
  have hPrin : M.principalEU σ a' ≤ M.principalEU (payoffOnly t) a' := by
    rw [H.principalEU_eq, H.principalEU_eq, hfib, hfib]
    apply Finset.sum_le_sum; intro x _
    exact hI2 x
  have hclass : M.InClass (payoffOnly t) := by
    rw [H.inClass_iff]
    intro p hp hw
    have hx : 0 < F p.1 := lt_of_lt_of_le (mul_pos hw (H.f_pos hp hw ha'A))
      (Finset.single_le_sum (fun q hq => hφnn q (Finset.mem_filter.mp hq).1)
        (Finset.mem_filter.mpr ⟨hp, rfl⟩))
    exact (ht p.1 hx).1
  have hfeas : M.IsFeasible (payoffOnly t) a' := by
    refine ⟨hclass, H.integrable _, ?_, ha'A, ?_⟩
    · rw [hAgent a' ha'A]; exact hsb.1.2.2.1.trans hW.le
    · intro b hb; rw [hAgent b hb, hAgent a' ha'A]; exact hargmax.2 b hb
  have := hsb.2 t a' hfeas
  linarith

end SignalModel

end Papers.Holmstrom1979
