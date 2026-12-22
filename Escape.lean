import Barrier
open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.R1

abbrev Point := ℝ × Bool
abbrev Rule := ℝ → Bool → ℝ
def nu : Measure Point := Measure.dirac (0,false) + Measure.dirac (1,true) +
  Measure.dirac (1,false)

def f (x : ℝ) (y : Bool) (b : ℝ) : ℝ :=
  if x=1 then (if y then p b*q b else p b*(1-q b)) else 1-p b

def fa (x : ℝ) (y : Bool) (b : ℝ) : ℝ :=
  if x=1 then (if y then 1/4*q b + p b*(1/1000) else 1/4*(1-q b) + p b*(-(1/1000)))
  else -(1/4)

def M : GeneralSignalModel Bool where
  A := A
  ν := nu
  H := H
  G x := x
  f := f
  fa := fa
  faa x y := deriv (fa x y)
  c := -1
  d := 1/100
  Hbar := 89/80

def s (x : ℝ) : ℝ := x

lemma ae_three (Q : Point → Prop) :
    (∀ᵐ z ∂nu, Q z) ↔ Q (0,false) ∧ Q (1,true) ∧ Q (1,false) := by
  simp [nu,ae_add_measure_iff,ae_dirac_eq,and_assoc]

lemma int_three (g : Point → ℝ) : Integrable g nu := by
  have h : ∀ z, Integrable g (Measure.dirac z) := fun _ => integrable_dirac (by simp)
  exact ((h _).add_measure (h _)).add_measure (h _)

lemma integral_three (g : Point → ℝ) :
    ∫ z, g z ∂nu = g (0,false) + g (1,true) + g (1,false) := by
  have h : ∀ z, Integrable g (Measure.dirac z) := fun _ => integrable_dirac (by simp)
  unfold nu
  rw [integral_add_measure ((h _).add_measure (h _)) (h _),integral_add_measure (h _) (h _)]
  simp only [integral_dirac]

theorem density : M.Density := by
  intro b _
  refine ⟨int_three _,?_⟩
  simp [M,integral_three,f]
  ring

lemma fb {b : ℝ} (hb : b ∈ A) :
    0 < 1-p b ∧ 0 < p b*q b ∧ 0 < p b*(1-q b) := by
  obtain ⟨l,h,m,n,_⟩ := bounds hb
  exact ⟨by linarith,mul_pos l (by linarith),mul_pos l (by linarith)⟩

theorem zeroFree : M.ZeroFreeAlongActions := by
  unfold GeneralSignalModel.ZeroFreeAlongActions
  simp only [M,ae_three,f,zero_ne_one,↓reduceIte,Bool.false_eq_true]
  exact ⟨fun _ h => (fb h).1,fun _ h => (fb h).2.1,fun _ h => (fb h).2.2⟩

lemma fD (x : ℝ) (y : Bool) (b : ℝ) : HasDerivAt (f x y) (fa x y b) b := by
  by_cases e : x = 1
  · subst x
    cases y
    · rw [show f 1 false = (fun z => p z * (1-q z)) by funext z; simp [f]]
      simp only [fa,Bool.false_eq_true,↓reduceIte]
      exact (pD b).mul ((qD b).const_sub 1)
    · rw [show f 1 true = (fun z => p z * q z) by funext z; simp [f]]
      simp only [fa,↓reduceIte]
      exact (pD b).mul (qD b)
  · rw [show f x y = (fun a => 1-p a) by funext a; simp [f,e],
        show fa x y b = -(1/4) by simp [fa,e]]
    exact (pD b).const_sub 1

theorem derivatives : M.DerivsWellDefined := by
  intro b hb
  have sub : 𝓝[≠] b ≤ 𝓟 A :=
    le_principal_iff.mpr (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hb))
  refine ⟨?_,fun x y => ⟨(fD x y b).hasDerivWithinAt,?_⟩⟩
  · change (𝓝[≠] b ⊓ 𝓟 A).NeBot
    rw [inf_eq_left.mpr sub]
    infer_instance
  · have hd : Differentiable ℝ (fa x y) := by
      unfold fa p q
      split_ifs <;> fun_prop
    exact (hd b).hasDerivAt.hasDerivWithinAt

lemma cdf (u : ℝ) : M.payoffDist u =
    (if u < 0 then fun _ => 0 else if u < 1 then fun b => 1-p b else fun _ => 1) := by
  funext b
  have hm : MeasurableSet (Prod.fst ⁻¹' Iic u : Set Point) := measurable_fst measurableSet_Iic
  unfold GeneralSignalModel.payoffDist
  rw [← integral_indicator hm]
  simp only [M,integral_three,Set.indicator,Set.mem_preimage,Set.mem_Iic,f,zero_ne_one,
    Bool.false_eq_true,↓reduceIte]
  split_ifs <;> linarith

theorem fosd : M.FaNonpos := by
  intro b _ u
  rw [cdf]
  split_ifs
  · exact ⟨0,(hasDerivAt_const _ _).hasDerivWithinAt,le_rfl⟩
  · exact ⟨_,((pD b).const_sub 1).hasDerivWithinAt,by norm_num⟩
  · exact ⟨0,(hasDerivAt_const _ _).hasDerivWithinAt,le_rfl⟩

theorem footnote : M.InFootnote21Class := by
  right
  rintro b hb ⟨g,hg⟩
  simp only [M,ae_three,f,fa,zero_ne_one,Bool.false_eq_true,↓reduceIte] at hg
  obtain ⟨_,h,j⟩ := hg
  obtain ⟨_,i,k'⟩ := fb hb
  rw [div_eq_iff i.ne'] at h
  rw [div_eq_iff k'.ne'] at j
  have a : g 1*p b = 1/4 := by linarith
  linarith [congrArg (fun z => z*q b) a,(bounds hb).1]

theorem informative : IsInformative M.A M.ν M.f := by
  rintro ⟨g,h,e⟩
  have k := e 0 zeroA
  have m := e (1/2) (by change (1/2:ℝ) ∈ A; norm_num [A])
  norm_num [M,ae_three,f,p,q] at k m
  obtain ⟨_,a,b⟩ := k
  obtain ⟨_,c,d⟩ := m
  have key : (g 1 true * h 1 0)*(g 1 false * h 1 (1/2)) =
      (g 1 false * h 1 0)*(g 1 true * h 1 (1/2)) := by ring
  rw [← a,← b,← c,← d] at key
  norm_num at key

theorem riskM : M.AgentRiskAverse := risk
theorem disM : M.MarginalDisutilityPos := Hdec
theorem Gconc : M.PrincipalConcave := by
  simp [GeneralSignalModel.PrincipalConcave,M]

theorem Gpos : M.PrincipalMarginalUtilityPos := by
  simp [GeneralSignalModel.PrincipalMarginalUtilityPos,M]

theorem band : M.StrictlyInsideBand s := by
  norm_num [GeneralSignalModel.StrictlyInsideBand,M,ae_three,s]

theorem marginal : M.AgentMarginalUtilityPosAt s 0 := by
  simp only [GeneralSignalModel.AgentMarginalUtilityPosAt,M,ae_three,s]
  exact ⟨marg_pos zeroA (by norm_num),marg_pos zeroA le_rfl,marg_pos zeroA le_rfl⟩

theorem marginalD : M.AgentMarginalUtilityDifferentiableAt s 0 := by
  simp only [GeneralSignalModel.AgentMarginalUtilityDifferentiableAt,M,ae_three,s]
  exact ⟨mixed 0,mixed 1,mixed 1⟩

lemma intD (g : Point → ℝ) : HasDerivAt (fun b => ∫ z, g z * M.f z.1 z.2 b ∂M.ν)
    (∫ z, g z * M.fa z.1 z.2 0 ∂M.ν) 0 := by
  simp only [M,integral_three]
  exact (((fD 0 false 0).const_mul _).add ((fD 1 true 0).const_mul _)).add
    ((fD 1 false 0).const_mul _)

theorem reg : M.DiffUnderIntegralAt s 0 := by
  refine ⟨int_three _,int_three _,int_three _,?_,?_,?_,?_⟩
  · intro u
    have hm : MeasurableSet (Prod.fst ⁻¹' Iic u : Set Point) := measurable_fst measurableSet_Iic
    have h := (intD ((Prod.fst ⁻¹' Iic u).indicator (fun _ => 1))).hasDerivWithinAt (s:=M.A)
    unfold GeneralSignalModel.payoffDist
    simp_rw [← integral_indicator hm]
    convert h using 1 <;> try rfl
    · funext b
      apply integral_congr_ae
      filter_upwards with z
      simp [Set.indicator]
    · apply integral_congr_ae
      filter_upwards with z
      simp [Set.indicator]
  · simpa only [one_mul] using (intD (fun _ => 1)).hasDerivWithinAt (s:=M.A)
  · exact (intD (fun z => M.H (s z.1) 0)).hasDerivWithinAt
  · exact (intD (fun z => M.G (z.1-s z.1))).hasDerivWithinAt

def E (l u v b : ℝ) := (1-p b)*l + p b*(q b*u+(1-q b)*v)
def Q (u v b : ℝ) := q b*H u b + (1-q b)*H v b
def W (l u v b : ℝ) := E (H l b) (H u b) (H v b) b

lemma eu (σ : Rule) (b : ℝ) : M.agentEU σ b = W (σ 0 false) (σ 1 true) (σ 1 false) b := by
  simp only [M,GeneralSignalModel.agentEU,integral_three,f,zero_ne_one,Bool.false_eq_true,
    ↓reduceIte,W,E]
  ring

lemma pe (σ : Rule) (b : ℝ) :
    M.principalEU σ b = p b-E (σ 0 false) (σ 1 true) (σ 1 false) b := by
  simp only [M,GeneralSignalModel.principalEU,integral_three,f,zero_ne_one,Bool.false_eq_true,
    ↓reduceIte,E]
  ring

theorem pe_base (b : ℝ) : M.principalEU (payoffOnly s) b = 0 := by
  rw [pe]
  simp only [payoffOnly,s,E]
  ring

lemma P_zero {b : ℝ} (hb : b ∈ A) : (1-b)*P 0 b = 1 := by
  have h := sub_pos.mpr hb.2
  simpa [P,R,Real.sqrt_sq h.le] using mul_inv_cancel₀ h.ne'

theorem base {b : ℝ} (hb : b ∈ A) : W 0 1 1 b = 89/80-b^2/100 := by
  have h := P_zero hb
  unfold W E H F corr
  rw [mul_zero,mul_one]
  unfold p
  have e : (1-b)*P 0 b*k b = k b := by rw [h,one_mul]
  unfold k at e ⊢
  linarith only [e]

theorem eu_base (b : ℝ) (hb : b ∈ A) :
    M.agentEU (payoffOnly s) b = 89/80-b^2/100 := by
  rw [eu]
  exact base hb

theorem eu_zero : M.agentEU (payoffOnly s) 0 = 89/80 := by
  rw [eu_base 0 zeroA]
  norm_num

theorem opt : IsArgmax (M.agentEU (payoffOnly s)) M.A 0 := by
  refine ⟨zeroA,fun b hb => ?_⟩
  rw [eu_zero,eu_base b hb]
  linarith [sq_nonneg b]

theorem unique : ∀ b, IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = 0 := by
  intro b h
  have z := h.2 0 zeroA
  rw [eu_zero,eu_base b h.1] at z
  nlinarith

theorem separated : M.AgentChoiceWellSeparated s 0 := by
  intro ε hε
  refine ⟨ε^2/100, by positivity, fun b hb hi => ?_⟩
  rw [eu_zero,eu_base b hb]
  rw [sub_zero] at hi
  nlinarith [sq_abs b]

theorem quadratic : M.AgentChoiceQuadraticGrowth s 0 := by
  refine ⟨1/100,by norm_num,1,by norm_num,fun b hb _ => ?_⟩
  rw [eu_zero,eu_base b hb]
  linarith

theorem quadratic' : M.AgentChoiceQuadraticLowerBound s 0 := by
  refine ⟨1/100,by norm_num,1,by norm_num,fun b hb _ => ?_⟩
  rw [eu_zero,eu_base b hb]
  linarith

lemma E_mono {b l i j L I J : ℝ} (hb : b ∈ A) (h1 : l ≤ L) (h2 : i ≤ I) (h3 : j ≤ J) :
    E l i j b ≤ E L I J b := by
  obtain ⟨a,c,d,e,_⟩ := bounds hb
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 (by linarith))
      (mul_le_mul_of_nonneg_left h3 (by linarith))) a.le)

lemma E_cap {b l i j B : ℝ} (hb : b ∈ A) (hl : l ≤ B)
    (hq : q b*i+(1-q b)*j ≤ B) : E l i j b ≤ B := by
  obtain ⟨a,c,_⟩ := bounds hb
  unfold E
  linarith only [mul_le_mul_of_nonneg_left hq a.le,
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr c.le)]

lemma welfare {l u v b : ℝ} (hb : b ∈ A) (hl : l ≤ 0) (hir : 89/80 ≤ W l u v b) :
    p b - E l u v b ≤ 0 := by
  have hc := M.aux_r1_concaveOn riskM hb
  have hd := (risk b hb).1
  have t0 := aux_gen_tangent_le hc hd 0 l
  have t1 := aux_gen_tangent_le hc hd 1 u
  have t2 := aux_gen_tangent_le hc hd 1 v
  let m := deriv (fun z => H z b) 1
  have hm : 0 < m := marg_pos hb le_rfl
  have hi : m ≤ deriv (fun z => H z b) 0 :=
    hc.antitoneOn_deriv (fun x _ => hd x) (mem_univ _) (mem_univ _) (by norm_num : (0:ℝ) ≤ 1)
  have le : H l b ≤ H 0 b + m*l := by
    change H l b ≤ H 0 b + deriv (fun z => H z b) 0 * (l-0) at t0
    linarith only [t0,mul_le_mul_of_nonpos_right hi hl]
  have hh : W l u v b ≤ W 0 1 1 b + m*(E l u v b - p b) := by
    calc
      _ ≤ E (H 0 b+m*l) (H 1 b + m*(u-1)) (H 1 b + m*(v-1)) b :=
        E_mono hb le t1 t2
      _ = _ := by unfold W E; ring
  rw [base hb] at hh
  exact le_of_not_gt fun h => by linarith [sq_nonneg b,mul_pos hm h]

lemma high_required {l u v b : ℝ} (hb : b ∈ A) (hl : l ≤ 1/100)
    (hu : u ≤ 101/100) (hv : v ≤ 101/100) (hir : 89/80 ≤ W l u v b) :
    1/5 < u ∧ 1/5 < v := by
  obtain ⟨_,_,a,c,_⟩ := bounds hb
  have m := H_low hb hl
  constructor
  · by_contra! hn
    have e : W l u v b ≤ E (3/100) (41/100) (31/20) b :=
      E_mono hb m (H_small hb hn) (H_top hb hv)
    have f : E (3/100) (41/100) (31/20) b ≤ 11/10 :=
      E_cap hb (by norm_num) (by linarith)
    linarith
  · by_contra! hn
    have e : W l u v b ≤ E (3/100) (31/20) (41/100) b :=
      E_mono hb m (H_top hb hu) (H_small hb hn)
    have f : E (3/100) (31/20) (41/100) b ≤ 11/10 :=
      E_cap hb (by norm_num) (by linarith)
    linarith

lemma Q_loss {u v b : ℝ} (hb : b ∈ A)
    (hu : 1/5 < u) (hv : 1/5 < v) (hu' : u ≤ 101/100) (hv' : v ≤ 101/100) :
    Q u v b ≤ Q u v 1 + (1-b)/20 := by
  have a : 0 ≤ q 1 := by norm_num [q]
  have d : 0 ≤ 1-q 1 := by norm_num [q]
  have diff : q 1-q b = (1-b)/1000 := by unfold q; ring
  have lo := H_floor hb hu hu'
  have hi := H_top hb hv'
  have dl : H v b-H u b ≤ 2 := by linarith
  have z := mul_le_mul_of_nonneg_left dl (show 0 ≤ (1-b)/1000 by linarith [hb.2])
  unfold Q
  linarith only [hb.2,z, mul_le_mul_of_nonneg_left (H_loss hb hu) a,
    mul_le_mul_of_nonneg_left (H_loss hb hv) d,
    congrArg (fun x => x*(H v b-H u b)) diff]

/-- Moving a strictly positive amount to the low state removes the
    singularity. The limit at the missing endpoint then beats every
    participating action, so none of them can be an argmax. -/
theorem escape {l u v b : ℝ} (hb : b ∈ A) (pos : 0 < l) (hl : l ≤ 1/100)
    (hu' : u ≤ 101/100) (hv' : v ≤ 101/100) (hir : 89/80 ≤ W l u v b) :
    W l u v b < W l u v 1 := by
  obtain ⟨hu,hv⟩ := high_required hb hl hu' hv' hir
  have u1 := H_floor hb hu hu'
  have v1 := H_floor hb hv hv'
  obtain ⟨_,_,a,c,_⟩ := bounds hb
  have hi : 3/10 ≤ Q u v b := by
    unfold Q
    linarith [mul_le_mul_of_nonneg_left u1 (show 0 ≤ q b by linarith),
      mul_le_mul_of_nonneg_left v1 (show 0 ≤ 1-q b by linarith)]
  have e : W l u v b = Q u v b - (1-b)/4*(Q u v b - H l b) := by
    unfold W Q E p
    ring
  have k : W l u v 1 = Q u v 1 := by unfold W Q E p; ring
  rw [e,k]
  have strength : 27/100 ≤ Q u v b - H l b := by linarith [H_low hb hl]
  linarith [hb.2,Q_loss hb hu hv hu' hv',
    mul_le_mul_of_nonneg_left strength (sub_nonneg.mpr hb.2.le)]

theorem no_gain (σ : Rule) (b : ℝ) (bd : M.InClass σ)
    (ha : IsArgmax (M.agentEU σ) M.A b) (hir : 89/80 ≤ M.agentEU σ b) :
    M.principalEU σ b ≤ 0 := by
  let l := σ 0 false
  let u := σ 1 true
  let v := σ 1 false
  have hb : b ∈ A := ha.1
  have box := bd.1
  simp only [M,ae_three,mem_Icc] at box
  have hl : l ≤ 1/100 := by unfold l; linarith [box.1.2]
  have huu : u ≤ 101/100 := by unfold u; linarith [box.2.1.2]
  have hvv : v ≤ 101/100 := by unfold v; linarith [box.2.2.2]
  rw [eu] at hir
  rw [pe]
  rcases le_or_gt l 0 with h | h
  · exact welfare hb h hir
  obtain ⟨hu,hv⟩ := high_required hb hl huu hvv hir
  have hh := escape hb h hl huu hvv hir
  have cont : ContinuousAt (W l u v) 1 := by
    have l1 := H_cont h
    have l2 := H_cont (by linarith : 0 < u)
    have l3 := H_cont (by linarith : 0 < v)
    unfold W E p q
    fun_prop
  have lim : (1:ℝ) ∈ closure A := by
    unfold A
    rw [closure_Ioo (by norm_num)]
    norm_num
  have bb : W l u v 1 ≤ W l u v b := by
    apply ContinuousWithinAt.closure_le lim cont.continuousWithinAt
      (continuousWithinAt_const (b:=W l u v b))
    intro z hz
    have := ha.2 z hz
    rw [eu,eu] at this
    exact this
  exact False.elim (hh.not_ge bb)

theorem second : M.IsSecondBest s 0 := by
  constructor
  · refine ⟨⟨?_,fun _ _ => int_three _⟩,int_three _,eu_zero.ge,opt⟩
    exact band.mono fun _ h => ⟨h.1.le,h.2.le⟩
  · intro t b hb
    rw [pe_base]
    exact no_gain _ b hb.1 hb.2.2.2 hb.2.2.1

theorem no_value : ¬ ∃ (σ : Rule) (b : ℝ), M.StrictlyParetoDominates σ b s 0 := by
  rintro ⟨σ,b,h,_,ha,hg,hb⟩
  rw [pe_base] at hg
  rw [eu_zero] at hb
  exact hg.not_ge (no_gain σ b h ha hb.le)

theorem inside : (0:ℝ) ∈ interior M.A :=
  mem_interior_iff_mem_nhds.mpr (isOpen_Ioo.mem_nhds zeroA)

theorem bounded_payoff : ∀ᵐ z ∂M.ν, |z.1| ≤ (1:ℝ) := by
  norm_num [M,ae_three]

/-- Negation of valuable_of_informative at universe zero. -/
theorem R1_false :
    ¬ (∀ {Y : Type} [MeasurableSpace Y] (N : GeneralSignalModel Y),
      N.Density → N.DerivsWellDefined → N.FaNonpos → N.InFootnote21Class →
      N.PrincipalConcave → ∀ (t : ℝ → ℝ) (a : ℝ), N.IsSecondBest t a →
      (∀ b, IsArgmax (N.agentEU (payoffOnly t)) N.A b → b = a) →
      a ∈ interior N.A → N.StrictlyInsideBand t → N.PrincipalMarginalUtilityPos →
      IsPreconnected N.A → N.AgentRiskAverse → N.MarginalDisutilityPos →
      N.AgentMarginalUtilityPosAt t a → N.AgentMarginalUtilityDifferentiableAt t a →
      N.AgentChoiceWellSeparated t a → N.AgentChoiceQuadraticGrowth t a →
      N.AgentChoiceQuadraticLowerBound t a → N.DiffUnderIntegralAt t a →
      N.ZeroFreeAlongActions → IsInformative N.A N.ν N.f →
      ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), N.StrictlyParetoDominates σ a' t a) :=
  fun h => no_value (h M density derivatives fosd footnote Gconc s 0 second unique inside
    band Gpos isPreconnected_Ioo riskM disM marginal marginalD separated quadratic quadratic'
    reg zeroFree informative)

/-- No compactness of the full action set required. On bounded output
    the only extra premise here controls marginal utilities on upper tails. -/
theorem bounded_repair {Y : Type*} [MeasurableSpace Y] (N : GeneralSignalModel Y)
    (hdens : N.Density) (hderiv : N.DerivsWellDefined)
    (hFa : N.FaNonpos) (h21 : N.InFootnote21Class) (hGconc : N.PrincipalConcave)
    (t : ℝ → ℝ) (a : ℝ)
    (hsb : N.IsSecondBest t a)
    (hinterior : a ∈ interior N.A) (hband : N.StrictlyInsideBand t)
    (hG : N.PrincipalMarginalUtilityPos) (hA : IsPreconnected N.A) (hconc : N.AgentRiskAverse)
    (hH2 : N.MarginalDisutilityPos) (hH1 : N.AgentMarginalUtilityPosAt t a)
    (hH1d : N.AgentMarginalUtilityDifferentiableAt t a) (hsep : N.AgentChoiceWellSeparated t a)
    (hquad : N.AgentChoiceQuadraticGrowth t a) (hquadlb : N.AgentChoiceQuadraticLowerBound t a)
    (hreg : N.DiffUnderIntegralAt t a)
    (hzf : N.ZeroFreeAlongActions) (hinf : IsInformative N.A N.ν N.f)
    {X : ℝ} (hx : ∀ᵐ z ∂N.ν, |z.1| ≤ X) (tail : N.auxR1RouteF a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), N.StrictlyParetoDominates σ a' t a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace N.A).exists_countable_dense_subset
  have h : GeneralSignalModel.AuxR1Setup N t a D :=
    ⟨hdens,hderiv,hFa,h21,hGconc,hsb,hinterior,hband,hG,hA,hconc,hH2,hH1,hH1d,hsep,
      hquad,hquadlb,hreg,hzf,hinf,hDA,hAD,hDc⟩
  exact N.aux_r1_dominates_of_routeFacts hdens hderiv hFa h21 hGconc t a hsb hinterior hband
    hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf
    (h.routeE_of_bounded hx) tail (h.routeI_of_bounded hx)

theorem tail_really_fails : ¬ M.auxR1RouteF 0 :=
  fun h => no_value (bounded_repair M density derivatives fosd footnote Gconc s 0 second inside
    band Gpos isPreconnected_Ioo riskM disM marginal marginalD separated quadratic quadratic'
    reg zeroFree informative bounded_payoff h)

end HolmstromRefutations.R1
end
