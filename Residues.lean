import Prop3

/-!
Negations of the two *full* unconfined signatures, including their negative
side conditions. Signatures follow FormalEcon 0747db1, Apache-2.0:
CertaintyEquivalentRule.lean:2852 and AdditionalSignalCertaintyEquivalent.lean:2622.
The existing implications for confined and deterred cases are used only to
exclude those cases. No unconfined result is invoked.
-/
open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.P3
set_option maxHeartbeats 800000

open Papers.Holmstrom1979.SignalModel

lemma not_compact : ¬ IsCompact M.A := by
  intro h
  have hc : IsClosed A := h.isClosed
  have e := hc.closure_eq
  unfold A at e
  rw [closure_Ioo (by norm_num : (-1/100:ℝ) ≠ 1/8)] at e
  have m : (1/8:ℝ) ∈ Icc (-1/100:ℝ) (1/8) := by norm_num
  rw [e] at m
  exact lt_irrefl _ m.2

lemma no_ceiling (c : ℝ) : ¬ ∀ w, M.c ≤ w → M.U w ≤ c := by
  intro h
  let a := max 1 (c+1)
  have he : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr (by unfold a; linarith [le_max_left (1:ℝ) (c+1)])
  have e : U (Real.exp a) ≤ c := h _ he
  rw [Ulog he,Real.log_exp] at e
  exact (show c < a by unfold a; linarith [le_max_right (1:ℝ) (c+1)]).not_ge e
lemma small_marginal (u : ℝ) (hu : 0 < u) : ∃ w, M.c ≤ w ∧ deriv M.U w < u := by
  let w := 2+u⁻¹
  have hw : 1 < w := by unfold w; linarith [inv_pos.mpr hu]
  refine ⟨w,hw.le,?_⟩
  change deriv U w < u
  rw [derivU,DU,if_neg hw.not_ge,inv_lt_comm₀ (by linarith) hu]
  unfold w; linarith
lemma matched_opt {b : ℝ} (h : M.StrictlyParetoDominates noise b s 0)
    {σ : Rule} (he : ∀ a ∈ M.A, M.agentEU σ a = M.agentEU noise a) :
    IsArgmax (M.agentEU σ) M.A b ∧ M.Hbar ≤ M.agentEU σ b := by
  have hm := h.2.2.1
  refine ⟨⟨hm.1,fun a ha => by rw [he a ha,he b hm.1]; exact hm.2 a ha⟩,?_⟩
  rw [he b hm.1]; exact second.1.2.2.1.trans h.2.2.2.2.le

/-- The unconfined CE lemma ending on line 2912 is false. -/
theorem CE2912_false :
    ¬ (∀ {Y : Type} [MeasurableSpace Y] {M : SignalModel Y}
    (_hM : M.Standing)
    (_hV : M.MarginalDisutilityPos)
    (_hFa : M.FaNonpos) (_hFa' : M.FaNegSomewhere) (_h21 : M.InFootnote21Class)
    (s : ℝ → ℝ) (a : ℝ) (_hsb : M.IsSecondBest s a) (_hinterior : a ∈ interior M.A)
    (_hband : M.StrictlyInsideBand s)
    (_hG : M.PrincipalMarginalUtilityPos) (_hA : IsPreconnected M.A)
    (_hU : M.AgentMarginalUtilityNonneg) (_hsep : M.AgentChoiceWellSeparated s a)
    (_hquad : M.AgentChoiceQuadraticGrowth s a)
    (_hquadlb : M.AgentChoiceQuadraticLowerBound s a) (_hreg : M.DiffUnderIntegralAt s a)
    (_hzf : M.ZeroFreeAlongActions) (_hni : IsNoninformative M.A M.ν M.f)
    {σ : ℝ → Y → ℝ} {a' : ℝ} (_hdom : M.StrictlyParetoDominates σ a' s a) {t : ℝ → ℝ}
    (_ht : M.InClass (payoffOnly t))
    (_htW : ∀ b ∈ M.A, M.agentEU (payoffOnly t) b = M.agentEU σ b)
    {L : ℝ × Y → ℝ} (_hL : Integrable (fun p => L p * M.f p.1 p.2 a') M.ν)
    (_hLt : ∀ᵐ p ∂M.ν, L p ≤ M.G (p.1 - t p.1))
    (_hLσ : ∫ p, L p * M.f p.1 p.2 a' ∂M.ν = M.principalEU σ a')
    (_htop : ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a') M.ν)
    (_hmU : Integrable (fun p : ℝ × Y => deriv M.G (p.1 - s p.1) / deriv M.U (s p.1) *
      (M.U (s p.1) - M.U M.c) * M.f p.1 p.2 a) M.ν)
    (_hsub : ∀ u₀ > 0, ∃ w, M.c ≤ w ∧ deriv M.U w < u₀)
    (_hlight : Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 a) M.ν)
    (_hlt : a < a')
    (_hcase : ¬ ((∃ Ub, (∀ w, M.c ≤ w → M.U w ≤ Ub) ∧
        IsCompact (M.A ∩ {b | M.V b ≤ Ub - M.agentEU (payoffOnly t) a'})) ∨
      (IsCompact M.A ∧
        Integrable (fun p : ℝ × Y => M.U (M.d + p.1) * M.f p.1 p.2 (sSup M.A)) M.ν)))
    (_hcase5 : ¬ ((∀ b ∈ M.A,
        Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
      ∃ v ∈ M.A, a' ≤ v ∧
        ((∀ b ∈ M.A, v < b →
          (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) + M.U M.c - M.V b <
            M.agentEU (payoffOnly t) a') ∨
        ∃ K₀ δ : ℝ, 0 < δ ∧ ∀ b ∈ M.A, v < b → M.agentEU (payoffOnly t) b +
          ∫ p in Prod.fst ⁻¹' Ioi K₀, (M.U (M.d + p.1) - M.U (t p.1)) * M.f p.1 p.2 b ∂M.ν ≤
            M.agentEU (payoffOnly t) a' - δ)))
    (_hcase7 : ¬ ((∀ b ∈ M.A,
          Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
        ∃ t' : ℝ → ℝ, ∃ a'' : ℝ, M.InClass (payoffOnly t') ∧
          Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t')) M.A a'' ∧
          M.Hbar ≤ M.agentEU (payoffOnly t') a'' ∧
          ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - t' p.1) * M.f p.1 p.2 a'') M.ν ∧
          ∃ v ∈ M.A, a'' ≤ v ∧
            ((∀ b ∈ M.A, v < b →
              (∫ p, (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b ∂M.ν) + M.U M.c - M.V b <
                M.agentEU (payoffOnly t') a'') ∨
            ∃ K₀ δ : ℝ, 0 < δ ∧ ∀ b ∈ M.A, v < b → M.agentEU (payoffOnly t') b +
              ∫ p in Prod.fst ⁻¹' Ioi K₀, (M.U (M.d + p.1) - M.U (t' p.1)) * M.f p.1 p.2 b ∂M.ν ≤
                M.agentEU (payoffOnly t') a'' - δ)))
    (_hcase7' : ¬ ((∀ b ∈ M.A,
          Integrable (fun p : ℝ × Y => (M.U (M.d + p.1) - M.U M.c) * M.f p.1 p.2 b) M.ν) ∧
        ∃ t' : ℝ → ℝ, ∃ a'' : ℝ, M.InClass (payoffOnly t') ∧
          Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly t')) M.A a'' ∧
          M.Hbar ≤ M.agentEU (payoffOnly t') a'' ∧
          ¬ Integrable (fun p : ℝ × Y => M.G (p.1 - t' p.1) * M.f p.1 p.2 a'') M.ν ∧
          ∃ v ∈ M.A, a'' ≤ v ∧
            ∀ L : ℕ, ∃ εmax > (0 : ℝ), ∃ Kmin : ℝ, ∀ ε' K' : ℝ, 0 < ε' → ε' ≤ εmax →
              Kmin ≤ K' → ∀ b ∈ M.A, v < b →
                M.agentEU (payoffOnly (auxGenSteer M t' ε' K' L)) b <
                  M.agentEU (payoffOnly (auxGenSteer M t' ε' K' L)) a'')),
    Integrable (fun p => M.G (p.1 - t p.1) * M.f p.1 p.2 a') M.ν) := by
  intro claim
  obtain ⟨b,hd,ho⟩ := dominant_heavy
  have hb := hd.2.2.1.1
  obtain ⟨m,hm,hx,hr,hf⟩ := aux_gen_sigma_algebra standing hb
  obtain ⟨t,ht,he,hF⟩ := aux_gen_ce_rule standing Unn hd.1 hb hm hx hr (hf noninfo)
  obtain ⟨L,hL,hLt,hLe⟩ := aux_gen_ce_principal standing Unn Gpos hd.1 hb hd.2.1 hm hx hF
  have hn := any_matching_rule_fails hd ho ht he
  have top : ¬ Integrable (fun z : Point => M.G (z.1-M.c)*M.f z.1 z.2 b) M.ν :=
    fun hi => hn (aux_gen_G_rule_integrable_of_top standing Unn Gpos ht hb hi)
  obtain ⟨D,hDA,hDc,hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxGenSetup M s 0 D := ⟨standing,second,band,Unn,interior_zero,reg,hDA,hAD,hDc⟩
  have u := H.mrs_gain_integrable sep growth Gpos strict_cdf noninfo
  have light := aux_gen_G_c_integrable_at_secondBest standing Gpos Unn second band u
  have c7 := aux_gen_false_of_confined_heavy_implementation standing marginal fosd
    isPreconnected_Ioo Gpos Unn second light
  have c7' := aux_gen_false_of_deterred_heavy_implementation standing marginal fosd
    isPreconnected_Ioo Gpos Unn second light
  apply hn
  refine claim standing marginal fosd strict_cdf footnote s 0 second interior_zero band Gpos
    isPreconnected_Ioo Unn sep growth lower reg zeroFree noninfo hd ht he hL hLt hLe top u
    small_marginal light (o0.trans ho) ?_ ?_ c7 c7'
  · rintro (⟨c,hc,_⟩|⟨hc,_⟩)
    · exact no_ceiling c hc
    · exact not_compact hc
  · rintro ⟨hg,hv⟩
    obtain ⟨hopt,hir⟩ := matched_opt hd he
    exact c7 ⟨hg,t,b,ht,hopt,hir,hn,hv⟩

/-- The additional-signal CE lemma ending on line 2699 is false too. -/
theorem CE2699_false :
    ¬ (∀ {Y₁ Y₂ : Type} [MeasurableSpace (Y₁ × Y₂)] {M : SignalModel (Y₁ × Y₂)}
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
    Integrable (fun p => M.G (p.1 - t p.1 p.2.1) * M.f p.1 p.2 a') M.ν) := by
  intro claim
  obtain ⟨b,hd,ho⟩ := dominant_heavy
  have hb := hd.2.2.1.1
  obtain ⟨m,hm,hx,hr,hf⟩ := aux_r4_sigma_algebra standing hb
  let project := fun p : Point => (p.1,p.2.1)
  obtain ⟨r,ht,he,hF⟩ := aux_r4_ce_rule project standing Unn hd.1 hb hm hx hr (hf noninfo_given)
  obtain ⟨L,hL,hLt,hLe⟩ := aux_r4_ce_principal project standing Unn Gpos hd.1 hb hd.2.1 hm hx hF
  let t := fun x i => r (x,i)
  have ht' : M.InClass (payoffAndFirst t) := ht
  have he' : ∀ a ∈ M.A, M.agentEU (payoffAndFirst t) a = M.agentEU noise a := he
  have hn := any_matching_rule_fails hd ho (t:=fun x => t x ()) ht' he'
  have top : ¬ Integrable (fun z : Point => M.G (z.1-M.c)*M.f z.1 z.2 b) M.ν :=
    fun hi => hn (aux_r4_G_rule_integrable_of_top standing Unn Gpos ht' hb hi)
  have u := aux_r4_mrs_gain_integrable standing marginal second_given interior_zero band Gpos
    Unn sep growth lower reg noninfo_given
  have light := aux_r4_G_c_integrable_at_secondBest standing Gpos Unn second_given band u
  have c7 := aux_r4_false_of_confined_heavy_implementation standing marginal fosd
    isPreconnected_Ioo Gpos Unn second_given light
  have c7' := aux_r4_false_of_deterred_heavy_implementation standing marginal fosd
    isPreconnected_Ioo Gpos Unn second_given light
  apply hn
  refine claim (M:=M) (t:=t) (σ:=noise) (a':=b) firstS 0 second_given unique interior_zero
    risk standing.principal_concave marginal fosd density standing.derivs_wellDefined given21
    band Gpos isPreconnected_Ioo Unn sep growth lower reg zeroFree noninfo_given hd hm hx hr
    ht' he' hF hL hLt hLe top u small_marginal light (o0.trans ho) ?_ ?_ c7 c7'
  · rintro (⟨c,hc,_⟩|⟨hc,_⟩)
    · exact no_ceiling c hc
    · exact not_compact hc
  · rintro ⟨hg,hv⟩
    obtain ⟨hopt,hir⟩ := matched_opt hd he'
    exact c7 ⟨hg,t,b,ht',hopt,hir,hn,hv⟩
end HolmstromRefutations.P3
