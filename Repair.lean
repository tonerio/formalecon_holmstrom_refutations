import Prop3

/-! An implementability-local repair for the two information equivalences.
No compactness, finite support, uniqueness or strictly negative CDF derivative
is required. The same purification lemma works for both observation maps. -/
open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
open Papers.Holmstrom1979.SignalModel
noncomputable section
namespace HolmstromRefutations.Repair
variable {Y : Type*} [MeasurableSpace Y] {N : SignalModel Y}

/-- Only actions actually implemented by a feasible rule need a principal envelope. -/
def Envelope (N : SignalModel Y) : Prop :=
  ∀ (σ : ℝ → Y → ℝ) (b : ℝ), N.IsFeasible σ b →
    Integrable (fun p : ℝ × Y => N.G (p.1 - N.c) * N.f p.1 p.2 b) N.ν

theorem of_positive_slope (hN : N.Standing) (hG : N.PrincipalMarginalUtilityPos)
    {u : ℝ} (hu : 0 < u) (hl : ∀ w, N.c ≤ w → u ≤ deriv N.U w) : Envelope N :=
  fun _ _ hf => aux_gen_G_c_integrable_of_marginal_utility_bddBelow hN hG hf.1
    hf.2.2.2.1 hf.2.1 hu hl

theorem of_first_moments (hN : N.Standing) (hG : N.PrincipalMarginalUtilityPos)
    (hx : ∀ b ∈ N.A, Integrable (fun p : ℝ × Y => p.1 * N.f p.1 p.2 b) N.ν) :
    Envelope N := by
  intro σ b hf
  have hb := hf.2.2.2.1
  have hi := (hN.density b hb).1
  let m := deriv N.G (-N.d)
  let a := N.G (-N.d) + m * (N.d-N.c)
  have hm := ((aux_continuous_G hN).comp_aestronglyMeasurable
    ((measurable_fst.sub_const N.c).aestronglyMeasurable (μ:=N.ν))).mul hi.aestronglyMeasurable
  refine integrable_of_le_of_le hm ?_ ?_ (hi.const_mul (N.G (-N.d)))
    ((hi.const_mul a).add ((hx b hb).const_mul m))
  · filter_upwards [aux_r4_G_rule_bounds hN hG hf.1,hN.support b hb] with p hp hfp
    exact mul_le_mul_of_nonneg_right (hp.1.trans hp.2) hfp.le
  · filter_upwards [hN.support b hb] with p hp
    have e := aux_gen_tangent_le (aux_concaveOn_G hN) hN.principal_concave.1
      (-N.d) (p.1-N.c)
    have bound : N.G (p.1-N.c) ≤ a + m*p.1 := by unfold a m; linarith
    simp only [Pi.add_apply]
    linarith [mul_le_mul_of_nonneg_right bound hp.le]

/-- The reduced rule preserves every agent payoff and weakly raises the principal
payoff at the implemented action. The terminal integrability check is explicit. -/
theorem purify {Z : Type*} (π : ℝ × Y → Z) (hN : N.Standing)
    (hU : N.AgentMarginalUtilityNonneg) (hG : N.PrincipalMarginalUtilityPos)
    {σ : ℝ → Y → ℝ} {b : ℝ} (hf : N.IsFeasible σ b) (htop : Envelope N)
    {m : MeasurableSpace (ℝ × Y)} (hm : m ≤ Prod.instMeasurableSpace)
    (hx : Measurable[m] (Prod.fst : ℝ × Y → ℝ))
    (hr : ∀ c ∈ N.A, AEStronglyMeasurable[m] (fun p => N.f p.1 p.2 c / N.f p.1 p.2 b) N.ν)
    (hk : ∀ F : ℝ × Y → ℝ, StronglyMeasurable[m] F → ∃ k : Z → ℝ, ∀ᵐ p ∂N.ν, F p = k (π p)) :
    ∃ t : Z → ℝ, N.IsFeasible (fun x y => t (π (x,y))) b ∧
      (∀ a ∈ N.A, N.agentEU (fun x y => t (π (x,y))) a = N.agentEU σ a) ∧
      N.principalEU σ b ≤ N.principalEU (fun x y => t (π (x,y))) b := by
  have hb := hf.2.2.2.1
  obtain ⟨t,ht,he,hF⟩ := aux_r4_ce_rule π hN hU hf.1 hb hm hx hr hk
  obtain ⟨L,hL,hLt,hLe⟩ := aux_r4_ce_principal π hN hU hG hf.1 hb hf.2.1 hm hx hF
  have hi := aux_r4_G_rule_integrable_of_top hN hU hG ht hb (htop σ b hf)
  refine ⟨t,⟨ht,hi,?_,hb,fun a ha => ?_⟩,he,?_⟩
  · rw [he b hb]; exact hf.2.2.1
  · rw [he a ha,he b hb]; exact hf.2.2.2.2 a ha
  · rw [← hLe]
    apply integral_mono_ae hL hi
    filter_upwards [hLt,hN.support b hb] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp hfp.le

theorem P3_repair (hN : N.Standing) (hV : N.MarginalDisutilityPos) (hFa : N.FaNonpos)
    (h21 : N.InFootnote21Class) {s : ℝ → ℝ} {a : ℝ} (hsb : N.IsSecondBest s a)
    (hint : a ∈ interior N.A) (hband : N.StrictlyInsideBand s)
    (hG : N.PrincipalMarginalUtilityPos) (hA : IsPreconnected N.A)
    (hU : N.AgentMarginalUtilityNonneg) (hsep : N.AgentChoiceWellSeparated s a)
    (hquad : N.AgentChoiceQuadraticGrowth s a) (hlb : N.AgentChoiceQuadraticLowerBound s a)
    (hreg : N.DiffUnderIntegralAt s a) (hz : N.ZeroFreeAlongActions) (htop : Envelope N) :
    (∃ σ b, N.StrictlyParetoDominates σ b s a) ↔ IsInformative N.A N.ν N.f := by
  refine ⟨?_,aux_gen_dominates_of_informative hN hV hFa h21 hsb hint hband hG hA hU
    hsep hquad hlb hreg hz⟩
  rintro ⟨σ,b,hd⟩ hn
  have hf : N.IsFeasible σ b :=
    ⟨hd.1,hd.2.1,hsb.1.2.2.1.trans hd.2.2.2.2.le,hd.2.2.1⟩
  obtain ⟨m,hm,hx,hr,hk⟩ := aux_gen_sigma_algebra hN hd.2.2.1.1
  obtain ⟨t,ht,_,hp⟩ := purify Prod.fst hN hU hG hf htop hm hx hr (hk hn)
  exact hd.2.2.2.1.not_ge (hp.trans (hsb.2 t b ht))

theorem R4_repair {Y₁ Y₂ : Type*} [MeasurableSpace (Y₁ × Y₂)] {P : SignalModel (Y₁ × Y₂)}
    (hP : P.Standing) (hV : P.MarginalDisutilityPos) (hFa : P.FaNonpos)
    (h21 : P.InFootnote21ClassGiven) {s : ℝ → Y₁ → ℝ} {a : ℝ} (hsb : P.IsSecondBestGiven s a)
    (hint : a ∈ interior P.A) (hband : P.StrictlyInsideBandGiven s)
    (hG : P.PrincipalMarginalUtilityPos) (hA : IsPreconnected P.A)
    (hU : P.AgentMarginalUtilityNonneg) (hsep : P.AgentChoiceWellSeparatedGiven s a)
    (hquad : P.AgentChoiceQuadraticGrowthGiven s a)
    (hlb : P.AgentChoiceQuadraticLowerBoundGiven s a)
    (hreg : P.DiffUnderIntegralAtGiven s a) (hz : P.ZeroFreeAlongActions) (htop : Envelope P) :
    (∃ σ b, P.StrictlyParetoDominatesGiven σ b s a) ↔ IsInformativeGiven P.A P.ν P.f := by
  refine ⟨?_,aux_r4_dominates_of_informativeGiven hP hV hFa h21 hsb hint hband hG hA hU
    hsep hquad hlb hreg hz⟩
  rintro ⟨σ,b,hd⟩ hn
  have hf : P.IsFeasible σ b :=
    ⟨hd.1,hd.2.1,hsb.1.2.2.1.trans hd.2.2.2.2.le,hd.2.2.1⟩
  obtain ⟨m,hm,hx,hr,hk⟩ := aux_r4_sigma_algebra hP hd.2.2.1.1
  obtain ⟨t,ht,_,hp⟩ := purify (fun z => (z.1,z.2.1)) hP hU hG hf htop hm hx hr (hk hn)
  exact hd.2.2.2.1.not_ge (hp.trans (hsb.2 (fun x y => t (x,y)) b ht))

open HolmstromRefutations.P3 in
theorem envelope_fails : ¬ Envelope M := fun h =>
  strict_without_information.2 ((P3_repair standing marginal fosd footnote second
    interior_zero band Gpos isPreconnected_Ioo Unn sep growth lower reg zeroFree h).mp
      strict_without_information.1)

open HolmstromRefutations.P3 in
/-- The *agent's* top is integrable separately at every action. This is not enough. -/
theorem agent_top_integrable (b : ℝ) (hb : b ∈ M.A) :
    Integrable (fun z : Point => M.U (M.d+z.1)*M.f z.1 z.2 b) M.ν := by
  have h : box (payoffOnly id) := by
    filter_upwards [base_box] with z hz using ⟨hz.1.trans hz.2,le_rfl⟩
  simpa only [M,zero_add,payoffOnly,id_eq] using (class_of_box h).2 b hb
end HolmstromRefutations.Repair
