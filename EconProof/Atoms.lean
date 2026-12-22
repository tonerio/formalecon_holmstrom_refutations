module

public import EconProof.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.H79

/-!
All quantities are rational except for two inverse-utility witnesses,
obtained by the intermediate value theorem. No global compactness of actions.
-/

abbrev Signal := Fin 1 → ℝ
abbrev Point := ℝ × Signal
abbrev Rule := ℝ → Signal → ℝ

def A : Set ℝ := Ioo (-1) 1
def y (t : ℝ) : Signal := fun _ => t
def L : Point := (0,y 0)
def I : Point := (2,y 0)
def J : Point := (2,y 1)
def K : Point := (2,y 2)

def nu : Measure Point :=
  Measure.dirac L + Measure.dirac I + Measure.dirac J + Measure.dirac K

def p (b : ℝ) : ℝ := (2+b)/4
def r (b : ℝ) : ℝ := b+b^2-b^3
def w (b : ℝ) : ℝ := b-b^2-b^3+b^4
def gap (b : ℝ) : ℝ := b^2 * (1-b^2) / 28000
def U (z : ℝ) : ℝ := 2*z-z^2/4
def V (b : ℝ) : ℝ := 7/4*p b + gap b
def high (i j b : ℝ) : ℝ := p b/3 + (i*r b + j*w b)/240
def mid (x : ℝ) : ℝ := x/2

open scoped Classical in
def f (x : ℝ) (z : Signal) : ℝ → ℝ :=
  if (x,z) = L then fun b => 1-p b else
  if (x,z) = I then high 2 1 else
  if (x,z) = J then high 2 0 else
  if (x,z) = K then high (-4) (-1) else fun _ => 0

def M : SignalModel Signal where
  A := A
  ν := nu
  U := U
  G := U
  V := V
  f := f
  fa x z := deriv (f x z)
  faa x z := deriv (deriv (f x z))
  c := -1
  d := 1
  Hbar := 0

lemma y_ne {i j : ℝ} (h : i ≠ j) : y i ≠ y j :=
  fun k => h (congrFun k 0)

lemma atoms :
    f 0 (y 0) = (fun b => 1-p b) ∧ f 2 (y 0) = high 2 1 ∧
    f 2 (y 1) = high 2 0 ∧ f 2 (y 2) = high (-4) (-1) := by
  have a : y 1 ≠ y 0 := y_ne (by norm_num)
  have b : y 2 ≠ y 0 := y_ne (by norm_num)
  have c : y 2 ≠ y 1 := y_ne (by norm_num)
  norm_num [f,L,I,J,K,a,b,c]

lemma ae_four (P : Point → Prop) :
    (∀ᵐ z ∂nu, P z) ↔ P L ∧ P I ∧ P J ∧ P K := by
  simp [nu,ae_add_measure_iff,ae_dirac_eq,and_assoc]

lemma int_four (F : Point → ℝ) : Integrable F nu := by
  have h : ∀ z, Integrable F (Measure.dirac z) := fun _ => integrable_dirac (by simp)
  exact (((h L).add_measure (h I)).add_measure (h J)).add_measure (h K)

lemma integral_four (F : Point → ℝ) :
    ∫ z, F z ∂nu = F L + F I + F J + F K := by
  have h : ∀ z, Integrable F (Measure.dirac z) := fun _ => integrable_dirac (by simp)
  unfold nu
  rw [integral_add_measure (((h L).add_measure (h I)).add_measure (h J)) (h K),
      integral_add_measure ((h L).add_measure (h I)) (h J), integral_add_measure (h L) (h I)]
  simp only [integral_dirac]

lemma cube : Odd 3 := ⟨1,rfl⟩

lemma bds {b : ℝ} (hb : b ∈ A) :
    -1 < b ∧ b < 1 ∧ b^2 < 1 ∧ -1 < b^3 ∧ b^3 < 1 ∧ 0 ≤ b^4 ∧ b^4 < 1 := by
  obtain ⟨h,j⟩ := hb
  have sq : b^2 < 1 := by nlinarith
  have m : -1 < b^3 := by simpa only [show (-1:ℝ)^3 = -1 by norm_num] using cube.strictMono_pow h
  have n : b^3 < 1 := by simpa using cube.strictMono_pow j
  have f := mul_pos (sub_pos.mpr sq) (show (0:ℝ) < 1+b^2 by positivity)
  exact ⟨h,j,sq,m,n,by positivity,by linarith⟩

lemma masses {b : ℝ} (hb : b ∈ A) :
    0 < 1-p b ∧ 0 < high 2 1 b ∧ 0 < high 2 0 b ∧ 0 < high (-4) (-1) b := by
  obtain ⟨h,j,s,m,n,k,l⟩ := bds hb
  unfold high p r w
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [sq_nonneg b]

lemma density (b : ℝ) (_hb : b ∈ M.A) :
    Integrable (fun z => M.f z.1 z.2 b) M.ν ∧ ∫ z, M.f z.1 z.2 b ∂M.ν = 1 := by
  refine ⟨int_four _,?_⟩
  obtain ⟨a,c,d,e⟩ := atoms
  change ∫ z : Point, f z.1 z.2 b ∂nu = 1
  rw [integral_four]
  simp only [L,I,J,K,a,c,d,e,high]
  ring

lemma support (b : ℝ) (hb : b ∈ M.A) : ∀ᵐ z ∂M.ν, 0 < M.f z.1 z.2 b := by
  obtain ⟨a,c,d,e⟩ := atoms
  simp only [M,ae_four,L,I,J,K,a,c,d,e]
  exact masses hb

lemma pD (b : ℝ) : HasDerivAt p (1/4) b := by
  exact ((hasDerivAt_id' b).const_add 2).div_const 4

def dr (b : ℝ) : ℝ := 1+2*b-3*b^2
def dw (b : ℝ) : ℝ := 1-2*b-3*b^2+4*b^3

lemma rD (b : ℝ) : HasDerivAt r (dr b) b := by
  have h := hasDerivAt_id' b
  convert (h.add (h.fun_pow 2)).sub (h.fun_pow 3) using 1 <;> try rfl
  unfold dr
  norm_num

lemma wD (b : ℝ) : HasDerivAt w (dw b) b := by
  have h := hasDerivAt_id' b
  convert ((h.sub (h.fun_pow 2)).sub (h.fun_pow 3)).add (h.fun_pow 4) using 1 <;> try rfl
  unfold dw
  norm_num

lemma highD (i j b : ℝ) :
    HasDerivAt (high i j) (1/12 + (i*dr b + j*dw b)/240) b := by
  convert ((pD b).div_const 3).add
    ((((rD b).const_mul i).add ((wD b).const_mul j)).div_const 240) using 1 <;> try rfl
  norm_num

lemma smooth (x : ℝ) (z : Signal) :
    Differentiable ℝ (f x z) ∧ Differentiable ℝ (deriv (f x z)) := by
  have h : ∀ i j, Differentiable ℝ (high i j) ∧ Differentiable ℝ (deriv (high i j)) := by
    intro i j
    refine ⟨fun b => (highD _ _ b).differentiableAt,?_⟩
    rw [show deriv (high i j) = fun b => 1/12+(i*dr b+j*dw b)/240 from
      funext fun b => (highD i j b).deriv]
    unfold dr dw
    fun_prop
  unfold f
  split_ifs
  · have k : ∀ b, HasDerivAt (fun b => 1-p b) (0-1/4) b :=
      fun b => (hasDerivAt_const b (1:ℝ)).sub (pD b)
    refine ⟨fun b => (k b).differentiableAt,?_⟩
    rw [show deriv (fun b => 1-p b) = fun _ => 0-1/4 from funext fun b => (k b).deriv]
    exact differentiable_const _
  · exact h _ _
  · exact h _ _
  · exact h _ _
  · simp

lemma acc {b : ℝ} (hb : b ∈ A) : AccPt b (𝓟 A) := by
  have sub : 𝓝[≠] b ≤ 𝓟 A :=
    le_principal_iff.mpr (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hb))
  unfold AccPt
  rw [inf_eq_left.mpr sub]
  infer_instance

lemma lr : M.LikelihoodRatioContinuous := by
  intro b hb
  refine ⟨acc hb,fun x z => ((smooth x z).1 b).hasDerivAt.hasDerivWithinAt,?_⟩
  have h : ({L,I,J,K} : Set Point).Finite := by simp
  apply (h.continuousOn _).mono
  rintro ⟨x,z⟩ hne
  change f x z b ≠ 0 at hne
  by_contra hnot
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hnot
  exact hne (by simp [f,hnot.1,hnot.2.1,hnot.2.2.1,hnot.2.2.2])


lemma UD (z : ℝ) : HasDerivAt U (2-z/2) z := by
  have h := hasDerivAt_id' z
  convert (h.const_mul 2).sub ((h.fun_pow 2).div_const 4) using 1 <;> try rfl
  norm_num
  ring

lemma UDD (z : ℝ) : HasDerivAt (deriv U) (-1/2) z := by
  rw [show deriv U = fun x => 2-x/2 from funext fun x => (UD x).deriv]
  convert (hasDerivAt_const z (2:ℝ)).sub ((hasDerivAt_id' z).div_const 2) using 1
  norm_num

lemma VD (b : ℝ) : HasDerivAt V (7/16+(2*b-4*b^3)/28000) b := by
  have h := hasDerivAt_id' b
  have k := ((h.fun_pow 2).mul ((hasDerivAt_const b (1:ℝ)).sub (h.fun_pow 2))).div_const 28000
  convert ((pD b).const_mul (7/4)).add k using 1 <;> try rfl
  norm_num
  ring

lemma risk : Differentiable ℝ U ∧ Differentiable ℝ (deriv U) ∧
    ∀ z, deriv (deriv U) z < 0 :=
  ⟨fun z => (UD z).differentiableAt,fun z => (UDD z).differentiableAt,
    fun z => by rw [(UDD z).deriv]; norm_num⟩

lemma concave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
    ∀ z, deriv (deriv M.G) z ≤ 0 := ⟨risk.1,risk.2.1, fun z => (risk.2.2 z).le⟩

lemma dis : M.MarginalDisutilityPos := by
  intro b hb
  obtain ⟨h,_,_,_,n,_⟩ := bds hb
  refine ⟨(VD b).differentiableAt.differentiableWithinAt,?_⟩
  change 0 < derivWithin V (Ioo (-1) 1) b
  rw [(VD b).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_of_mem_nhds
    (isOpen_Ioo.mem_nhds hb))]
  linarith

lemma band : M.StrictlyInsideBand mid := by
  unfold SignalModel.StrictlyInsideBand
  simp only [M,ae_four,L,I,J,K,mid]
  norm_num

lemma agent_pos : M.AgentMarginalUtilityNonneg := by
  unfold SignalModel.AgentMarginalUtilityNonneg
  simp only [M,ae_four,L,I,J,K,mem_Icc]
  refine ⟨?_,?_,?_,?_⟩ <;> intro z hz <;> rw [(UD z).deriv] <;> linarith [hz.2]

lemma cdf (t : ℝ) : M.payoffDist t =
    (if t < 0 then fun _ => 0 else if t < 2 then fun b => 1-p b else fun _ => 1) := by
  funext b
  have hm : MeasurableSet (Prod.fst ⁻¹' Iic t : Set Point) := measurable_fst measurableSet_Iic
  obtain ⟨a,c,d,e⟩ := atoms
  unfold SignalModel.payoffDist
  rw [← integral_indicator hm]
  simp only [M,integral_four,L,I,J,K,Set.indicator,Set.mem_preimage,Set.mem_Iic,a,c,d,e]
  split_ifs <;> first | linarith | (unfold high; ring)

lemma fosd : M.FaNonpos := by
  intro b _ t
  rw [cdf]
  split_ifs
  · exact ⟨0,(hasDerivAt_const _ _).hasDerivWithinAt,le_rfl⟩
  · exact ⟨_,((hasDerivAt_const _ _).sub (pD b)).hasDerivWithinAt,by norm_num⟩
  · exact ⟨0,(hasDerivAt_const _ _).hasDerivWithinAt,le_rfl⟩

/-- The two projective score numerators have a constant Bézout combination. -/
lemma no_stationary (b : ℝ) :
    ¬ ((2+b)*dr b-r b=0 ∧ (2+b)*dw b-w b=0) := by
  rintro ⟨h,k⟩
  have cert : (61+69*b-201*b^2-81*b^3)*((2+b)*dr b-r b) +
      (15-161*b-54*b^2)*((2+b)*dw b-w b) = 152 := by
    unfold r w dr dw
    ring
  rw [h,k] at cert
  norm_num at cert

theorem footnote : M.InFootnote21Class := by
  right
  intro b hb
  rintro ⟨g,hg⟩
  obtain ⟨_,c,d,e⟩ := atoms
  obtain ⟨_,x,y',z⟩ := masses hb
  simp only [M,ae_four,L,I,J,K,c,d,e,(highD _ _ _).deriv] at hg
  obtain ⟨_,h₁,h₂,h₃⟩ := hg
  rw [div_eq_iff x.ne'] at h₁
  rw [div_eq_iff y'.ne'] at h₂
  rw [div_eq_iff z.ne'] at h₃
  unfold high p at h₁ h₂ h₃
  have cut : (2+b)*g 2 = 1 := by linarith
  have hr : dr b = r b*g 2 := by linarith
  have hw : dw b = w b*g 2 := by linarith
  apply no_stationary b
  rw [hr,hw]
  constructor <;> linarith [congrArg (fun x => x*r b) cut,congrArg (fun x => x*w b) cut]

end HolmstromRefutations.H79
end
