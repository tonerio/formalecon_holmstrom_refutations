import Atoms
open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.H79

def ev (l i j k b : ℝ) : ℝ :=
  l*(1-p b) + i*high 2 1 b + j*high 2 0 b + k*high (-4) (-1) b

lemma ev_eq (l i b : ℝ) : ev l i i i b = l*(1-p b) + i*p b := by
  unfold ev high
  ring

lemma ev_mono {l i j k l' i' j' k' b : ℝ} (hb : b ∈ A)
    (hl : l ≤ l') (hi : i ≤ i') (hj : j ≤ j') (hk : k ≤ k') :
    ev l i j k b ≤ ev l' i' j' k' b := by
  obtain ⟨c,d,e,g⟩ := masses hb
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hl c.le)
    (mul_le_mul_of_nonneg_right hi d.le)) (mul_le_mul_of_nonneg_right hj e.le))
    (mul_le_mul_of_nonneg_right hk g.le)

lemma principal (σ : Rule) (b : ℝ) : M.principalEU σ b =
    ev (U (0-σ 0 (y 0))) (U (2-σ 2 (y 0))) (U (2-σ 2 (y 1))) (U (2-σ 2 (y 2))) b := by
  obtain ⟨a,c,d,e⟩ := atoms
  simp only [SignalModel.principalEU,M,integral_four,L,I,J,K,a,c,d,e,ev]

lemma agent (σ : Rule) (b : ℝ) : M.agentEU σ b =
    ev (U (σ 0 (y 0))) (U (σ 2 (y 0))) (U (σ 2 (y 1))) (U (σ 2 (y 2))) b - V b := by
  obtain ⟨a,c,d,e⟩ := atoms
  simp only [SignalModel.agentEU,M,integral_four,L,I,J,K,a,c,d,e,ev,high]
  ring

lemma pea (b : ℝ) : M.principalEU (payoffOnly mid) b = 7/4*p b := by
  rw [principal]
  simp only [payoffOnly,ev_eq,mid,U]
  ring

lemma aea (b : ℝ) : M.agentEU (payoffOnly mid) b = -gap b := by
  rw [agent]
  simp only [payoffOnly,ev_eq,mid,U,V]
  ring

lemma zero_mem : (0:ℝ) ∈ A := by norm_num [A]

lemma inside : (0:ℝ) ∈ interior M.A := mem_interior_iff_mem_nhds.mpr
  (isOpen_Ioo.mem_nhds zero_mem)

lemma zero_eu : M.agentEU (payoffOnly mid) 0 = 0 := by rw [aea]; norm_num [gap]

lemma zero_pe : M.principalEU (payoffOnly mid) 0 = 7/8 := by rw [pea]; norm_num [p]

lemma gap_pos {b : ℝ} (hb : b ∈ A) (hne : b ≠ 0) : 0 < gap b := by
  have hs := (bds hb).2.2.1
  exact div_pos (mul_pos (sq_pos_of_ne_zero hne) (sub_pos.mpr hs)) (by norm_num)

lemma gap_nn {b : ℝ} (hb : b ∈ A) : 0 ≤ gap b := by
  by_cases h : b = 0
  · subst b; norm_num [gap]
  exact (gap_pos hb h).le

lemma agent_opt : IsArgmax (M.agentEU (payoffOnly mid)) M.A 0 := by
  refine ⟨zero_mem, fun b hb => ?_⟩
  rw [zero_eu,aea]
  exact neg_nonpos.mpr (gap_nn hb)

lemma unique : ∀ b, IsArgmax (M.agentEU (payoffOnly mid)) M.A b → b = 0 := by
  intro b hb
  by_contra h
  have hi := hb.2 0 zero_mem
  rw [zero_eu,aea] at hi
  linarith [gap_pos hb.1 h]

lemma welfare (σ : Rule) {b : ℝ} (hb : b ∈ A) :
    M.principalEU σ b + M.agentEU σ b ≤ 7/4*p b - gap b := by
  have l (q : ℝ) : U (0-q)+U q ≤ 0 := by unfold U; nlinarith [sq_nonneg q]
  have u (q : ℝ) : U (2-q)+U q ≤ 7/2 := by unfold U; nlinarith [sq_nonneg (q-1)]
  have h := ev_mono hb (l (σ 0 (y 0))) (u (σ 2 (y 0))) (u (σ 2 (y 1))) (u (σ 2 (y 2)))
  rw [ev_eq] at h
  rw [principal,agent]
  unfold ev at h ⊢
  unfold V
  linarith only [h]

lemma budget (σ : Rule) {b : ℝ} (hb : b ∈ A) (hl : b ≤ 0) (hir : 0 ≤ M.agentEU σ b) :
    M.principalEU σ b ≤ M.principalEU (payoffOnly mid) 0 := by
  rw [zero_pe]
  have h := welfare σ hb
  unfold p at h
  linarith [gap_nn hb]

lemma ev_poly (l i j k b : ℝ) :
    ev l i j k b - V b =
      (l/2 + (i+j+k)/6 - 7/8) +
      ((i+j+k)/12-l/4-7/16)*b +
      ((2*i+2*j-4*k)/240)*r b + ((i-k)/240)*w b - gap b := by
  unfold ev V high p
  ring

/-- A single signal split exposes only one projection of the probability curve.
    The projection is in the 0/left-limit/right-limit triangle on b > 0. -/
lemma chord {b q : ℝ} (hb : b ∈ A) (hp : 0 < b) (hq : 0 ≤ q) (hq' : q ≤ 1/2) :
    b ≤ r b + q*w b ∧ r b + q*w b ≤ 1 := by
  have hu := hb.2
  have a : 0 ≤ 1-b := by linarith
  have hw : 0 ≤ w b := by
    rw [show w b = b*(1-b)^2*(1+b) by unfold w; ring]
    positivity
  constructor
  · have : 0 ≤ b^2*(1-b) := by positivity
    unfold r
    linarith [mul_nonneg hq hw]
  · have v : b*(1+b) ≤ 2 := by nlinarith
    have h : 0 ≤ 1+b-q*(b*(1+b)) := by
      linarith [mul_le_mul_of_nonneg_left v hq]
    unfold r w
    linarith only [mul_nonneg (sq_nonneg (1-b)) h]

lemma trapped {F : ℝ → ℝ} {b C D T q : ℝ}
    (e : ∀ z, F z = C+D*z+T*(r z+q*w z)-gap z)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (h : IsArgmax F A b) :
    b ≤ 0 := by
  by_contra! hp
  have hc : Continuous F := by
    rw [funext e]
    unfold r w gap
    fun_prop
  have ext : ∀ z ∈ closure A, F z ≤ F b :=
    fun _ hz => le_on_closure h.2 hc.continuousOn continuousOn_const hz
  have ha : closure A = Icc (-1) 1 := closure_Ioo (by norm_num)
  rw [ha] at ext
  have l := ext (-1) (by norm_num)
  have o := ext 0 (by norm_num)
  have u := ext 1 (by norm_num)
  rw [e (-1)] at l
  rw [e 0] at o
  rw [e 1] at u
  norm_num [r,w,gap] at l o u
  obtain ⟨lo,hi⟩ := chord h.1 hp hq hq'
  let z := r b+q*w b
  have hs : C+D*b+T*z ≤ F b := by
    have i : 0 ≤ z-b := sub_nonneg.mpr lo
    have j : 0 ≤ z+b := by unfold z; linarith
    have k : 0 ≤ 1-z := sub_nonneg.mpr hi
    linarith only [mul_le_mul_of_nonneg_left l i,mul_le_mul_of_nonneg_left u j,
      mul_le_mul_of_nonneg_left o k]
  unfold z at hs
  linarith only [hs,e b,gap_pos h.1 hp.ne']

theorem binary {σ : Rule} {b : ℝ}
    (two : σ 2 (y 0) = σ 2 (y 1) ∨ σ 2 (y 0) = σ 2 (y 2) ∨ σ 2 (y 1) = σ 2 (y 2))
    (harg : IsArgmax (M.agentEU σ) M.A b) : b ≤ 0 := by
  let i := U (σ 2 (y 0))
  let j := U (σ 2 (y 1))
  let k := U (σ 2 (y 2))
  let l := U (σ 0 (y 0))
  obtain ⟨q,hq,hq',he⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1/2 ∧ (i-k)/240 = ((2*i+2*j-4*k)/240)*q := by
    unfold i j k
    rcases two with h | h | h
    · exact ⟨1/4,by norm_num,by norm_num,by rw [h]; ring⟩
    · exact ⟨0,by norm_num,by norm_num,by rw [h]; ring⟩
    · exact ⟨1/2,by norm_num,by norm_num,by rw [h]; ring⟩
  apply trapped (C:=l/2+(i+j+k)/6-7/8) (D:=(i+j+k)/12-l/4-7/16)
    (T:=(2*i+2*j-4*k)/240) _ hq hq' harg
  intro z
  rw [agent,ev_poly]
  change l/2+(i+j+k)/6-7/8 + ((i+j+k)/12-l/4-7/16)*z +
    ((2*i+2*j-4*k)/240)*r z + (i-k)/240*w z - gap z = _
  rw [he]
  ring

theorem sb : M.IsSecondBest mid 0 := by
  constructor
  · refine ⟨⟨?_,fun _ _ => int_four _⟩,int_four _,?_,agent_opt⟩
    · exact band.mono fun _ h => ⟨h.1.le,h.2.le⟩
    · exact zero_eu.ge
  · intro s b hb
    exact budget _ hb.2.2.2.1 (binary (Or.inl rfl) hb.2.2.2) hb.2.2.1

def Dich (N : SignalModel Signal) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ E : Set Signal, MeasurableSet E ∧ ∃ (u v : ℝ → ℝ) (b : ℝ),
    N.StrictlyParetoDominates (dichotomousContract E u v) b s a

theorem no_dich : ¬ Dich M mid 0 := by
  classical
  rintro ⟨E,_,u,v,b,_,_,h,better,hb⟩
  have neg : b ≤ 0 := by
    apply binary _ h
    unfold dichotomousContract
    split_ifs <;> simp
  rw [zero_eu] at hb
  exact better.not_ge (budget _ h.1 neg hb.le)

lemma pay {v : ℝ} (lo : 7/4 - 1/100 ≤ v) (hi : v ≤ 7/4 + 1/100) :
    ∃ z ∈ Icc (49/50:ℝ) (51/50), U z = v := by
  have h : Continuous U := by unfold U; fun_prop
  apply intermediate_value_Icc (by norm_num : (49/50:ℝ) ≤ 51/50) h.continuousOn
  unfold U
  constructor <;> linarith

open scoped Classical in
def shift (u v : ℝ) : Rule :=
  fun x z => if x = 2 then (if z = y 0 then u else if z = y 1 then v else 1) else 0

lemma shift_atoms (u v : ℝ) :
    shift u v 0 (y 0) = 0 ∧ shift u v 2 (y 0) = u ∧
    shift u v 2 (y 1) = v ∧ shift u v 2 (y 2) = 1 := by
  norm_num [shift,y_ne (show (1:ℝ) ≠ 0 by norm_num),y_ne (show (2:ℝ) ≠ 0 by norm_num),
    y_ne (show (2:ℝ) ≠ 1 by norm_num)]

lemma shift_class {u v : ℝ} (hu : u ∈ Icc (49/50:ℝ) (51/50))
    (hv : v ∈ Icc (49/50:ℝ) (51/50)) : M.InClass (shift u v) := by
  refine ⟨?_,fun _ _ => int_four _⟩
  obtain ⟨e,f',g,h⟩ := shift_atoms u v
  simp only [M,ae_four,L,I,J,K,e,f',g,h,mem_Icc]
  obtain ⟨_,_⟩ := hu
  obtain ⟨_,_⟩ := hv
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

lemma shift_eu {u v : ℝ} (hu : U u = 7/4 + 1/100) (hv : U v = 7/4 - 1/100) (b : ℝ) :
    M.agentEU (shift u v) b = (1-b^2)*(7*b-13*b^2)/168000 := by
  obtain ⟨e,f',g,h⟩ := shift_atoms u v
  rw [agent,e,f',g,h,hu,hv,ev_poly]
  unfold U r w gap
  ring

lemma shift_arg {u v : ℝ} (hu : U u = 7/4 + 1/100) (hv : U v = 7/4 - 1/100) :
    IsArgmax (M.agentEU (shift u v)) M.A (1/4) := by
  refine ⟨by change (1/4:ℝ) ∈ A; norm_num [A],fun b hb => ?_⟩
  rw [shift_eu hu hv,shift_eu hu hv]
  obtain ⟨l,_,s,_⟩ := bds hb
  have k : 0 ≤ 225+8*b-208*b^2 := by linarith
  linarith only [mul_nonneg k (sq_nonneg (4*b-1))]

lemma shift_principal {u v : ℝ} (hu : u ∈ Icc (49/50:ℝ) (51/50))
    (hv : v ∈ Icc (49/50:ℝ) (51/50)) :
    M.principalEU (payoffOnly mid) 0 < M.principalEU (shift u v) (1/4) := by
  have h : ∀ z ∈ Icc (49/50:ℝ) (51/50), 17/10 ≤ U (2-z) := by
    intro z hz
    unfold U
    nlinarith [hz.1,hz.2]
  obtain ⟨e,f',g,k⟩ := shift_atoms u v
  rw [zero_pe,principal,e,f',g,k]
  apply lt_of_lt_of_le _ (ev_mono (b:=1/4) (by norm_num [A]) le_rfl
    (h _ hu) (h _ hv) (h 1 (by norm_num)))
  rw [ev_eq]
  norm_num [U,p]

theorem valuable : ∃ (σ : Rule) (a' : ℝ), M.StrictlyParetoDominates σ a' mid 0 := by
  obtain ⟨u,hu,eu⟩ := pay (by norm_num : (7/4:ℝ)-1/100 ≤ 7/4+1/100) le_rfl
  obtain ⟨v,hv,ev'⟩ := pay le_rfl (by norm_num : (7/4:ℝ)-1/100 ≤ 7/4+1/100)
  refine ⟨shift u v,1/4,shift_class hu hv,int_four _,shift_arg eu ev',
    shift_principal hu hv,?_⟩
  rw [zero_eu,shift_eu eu ev']
  norm_num

theorem R3_false :
    ¬ (∀ {n : ℕ} (N : SignalModel (Fin n → ℝ)) (s : ℝ → ℝ) (a : ℝ),
      N.IsSecondBest s a →
      (∀ b, IsArgmax (N.agentEU (payoffOnly s)) N.A b → b = a) →
      a ∈ interior N.A → N.LikelihoodRatioContinuous →
      (∃ (σ : ℝ → (Fin n → ℝ) → ℝ) (a' : ℝ), N.StrictlyParetoDominates σ a' s a) →
      ∃ Y₀ : Set (Fin n → ℝ), MeasurableSet Y₀ ∧ ∃ (u v : ℝ → ℝ) (a' : ℝ),
        N.StrictlyParetoDominates (dichotomousContract Y₀ u v) a' s a) :=
  fun h => no_dich (h M mid 0 sb unique inside lr valuable)

theorem R3_conc_false :
    ¬ (∀ {n : ℕ} (N : SignalModel (Fin n → ℝ)) (s : ℝ → ℝ) (a : ℝ),
      N.IsSecondBest s a →
      (∀ b, IsArgmax (N.agentEU (payoffOnly s)) N.A b → b = a) →
      a ∈ interior N.A → N.LikelihoodRatioContinuous →
      (Differentiable ℝ N.U ∧ Differentiable ℝ (deriv N.U) ∧
        ∀ z, deriv (deriv N.U) z < 0) →
      (Differentiable ℝ N.G ∧ Differentiable ℝ (deriv N.G) ∧
        ∀ z, deriv (deriv N.G) z ≤ 0) →
      (∀ b ∈ N.A, Integrable (fun z => N.f z.1 z.2 b) N.ν ∧
        ∫ z, N.f z.1 z.2 b ∂N.ν = 1) →
      (∀ b ∈ N.A, ∀ᵐ z ∂N.ν, 0 < N.f z.1 z.2 b) → N.MarginalDisutilityPos →
      N.FaNonpos → IsPreconnected N.A → N.AgentMarginalUtilityNonneg →
      N.InFootnote21Class → N.StrictlyInsideBand s →
      (∃ (σ : ℝ → (Fin n → ℝ) → ℝ) (a' : ℝ), N.StrictlyParetoDominates σ a' s a) →
      ∃ Y₀ : Set (Fin n → ℝ), MeasurableSet Y₀ ∧ ∃ (u v : ℝ → ℝ) (a' : ℝ),
        N.StrictlyParetoDominates (dichotomousContract Y₀ u v) a' s a) :=
  fun h => no_dich (h M mid 0 sb unique inside lr risk concave density support dis
    fosd isPreconnected_Ioo agent_pos footnote band valuable)

/-! Exact structural repair. A fixed cut need only distinguish the signal
    conditional on the payoff, not globally. No change to admissibility. -/
section Coding
variable {Y : Type*} [MeasurableSpace Y] {N : SignalModel Y}

def Decodes (N : SignalModel Y) (E : Set Y) : Prop :=
  ∃ u v : ℝ → Y, ∀ᵐ z ∂N.ν,
    (z.2 ∈ E → z.2 = u z.1) ∧ (z.2 ∉ E → z.2 = v z.1)

theorem congr_rule {σ τ : ℝ → Y → ℝ} {b a : ℝ} {s : ℝ → ℝ}
    (eq : ∀ᵐ z ∂N.ν, σ z.1 z.2 = τ z.1 z.2)
    (h : N.StrictlyParetoDominates σ b s a) : N.StrictlyParetoDominates τ b s a := by
  have ag : N.agentEU σ = N.agentEU τ := by
    funext x
    apply integral_congr_ae
    filter_upwards [eq] with z hz
    simp only [hz]
  have pp : (fun z : ℝ × Y => N.G (z.1-σ z.1 z.2)*N.f z.1 z.2 b) =ᵐ[N.ν]
      fun z => N.G (z.1-τ z.1 z.2)*N.f z.1 z.2 b := by
    filter_upwards [eq] with z hz
    simp only [hz]
  obtain ⟨⟨bd,ht⟩,hp,hm,h₁,h₂⟩ := h
  rw [ag] at hm h₂
  refine ⟨⟨?_,?_⟩,hp.congr pp,hm,h₁.trans_eq (integral_congr_ae pp),h₂⟩
  · filter_upwards [eq,bd] with z he hz
    exact he ▸ hz
  · intro x hx
    apply (ht x hx).congr
    filter_upwards [eq] with z hz
    simp only [hz]

theorem binary_repair {s : ℝ → ℝ} {a : ℝ} {E : Set Y}
    (me : MeasurableSet E) (dec : Decodes N E)
    (h : ∃ (σ : ℝ → Y → ℝ) (b : ℝ), N.StrictlyParetoDominates σ b s a) :
    ∃ Y₀ : Set Y, MeasurableSet Y₀ ∧ ∃ (u v : ℝ → ℝ) (a' : ℝ),
      N.StrictlyParetoDominates (dichotomousContract Y₀ u v) a' s a := by
  obtain ⟨u,v,huv⟩ := dec
  obtain ⟨σ,b,hσ⟩ := h
  refine ⟨E,me,fun x => σ x (u x),fun x => σ x (v x),b,congr_rule ?_ hσ⟩
  filter_upwards [huv] with z hz
  unfold dichotomousContract
  split
  · exact congrArg (σ z.1) (hz.1 ‹_›)
  · exact congrArg (σ z.1) (hz.2 ‹_›)

theorem two_signals [MeasurableSingletonClass Y] {s : ℝ → ℝ} {a : ℝ}
    (m n : Y) (supp : ∀ᵐ z ∂N.ν, z.2 = m ∨ z.2 = n)
    (h : ∃ (σ : ℝ → Y → ℝ) (b : ℝ), N.StrictlyParetoDominates σ b s a) :
    ∃ E : Set Y, MeasurableSet E ∧ ∃ (u v : ℝ → ℝ) (a' : ℝ),
      N.StrictlyParetoDominates (dichotomousContract E u v) a' s a := by
  refine binary_repair (measurableSet_singleton m) ⟨fun _ => m,fun _ => n,?_⟩ h
  filter_upwards [supp] with z hz
  exact ⟨fun h => h, fun h => hz.resolve_left h⟩

end Coding

/-- The counterexample itself uses only three signal values. -/
theorem three_signals : ∀ᵐ z ∂M.ν, z.2 = y 0 ∨ z.2 = y 1 ∨ z.2 = y 2 := by
  simp [M,ae_four,L,I,J,K]

theorem lossless_iff {n : ℕ} (N : SignalModel (Fin n → ℝ)) (E : Set (Fin n → ℝ)) :
    Decodes N E ↔ ∀ σ : ℝ → (Fin n → ℝ) → ℝ, ∃ u v : ℝ → ℝ,
      ∀ᵐ z ∂N.ν, σ z.1 z.2 = dichotomousContract E u v z.1 z.2 := by
  constructor
  · rintro ⟨g,h,e⟩ σ
    refine ⟨fun x => σ x (g x),fun x => σ x (h x),?_⟩
    filter_upwards [e] with z hz
    unfold dichotomousContract
    split
    · exact congrArg (σ z.1) (hz.1 ‹_›)
    · exact congrArg (σ z.1) (hz.2 ‹_›)
  · intro h
    choose u v e using fun i : Fin n => h (fun _ r => r i)
    refine ⟨fun x i => u i x,fun x i => v i x,?_⟩
    filter_upwards [ae_all_iff.mpr e] with z hz
    constructor
    · intro he
      funext i
      simpa [dichotomousContract,he] using hz i
    · intro he
      funext i
      simpa [dichotomousContract,he] using hz i

end HolmstromRefutations.H79
end
