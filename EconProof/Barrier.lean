module

public import EconProof.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.R1

/-! ## An escaping low-payoff state
A finite, bounded-output nonseparable model with an open upper effort boundary.
The singular point of the formula is excluded from the action set. -/

def A : Set ℝ := Ioo (-1/100) 1

def p (b : ℝ) : ℝ := (3+b)/4
def q (b : ℝ) : ℝ := 1/2 + b/1000
def k (b : ℝ) : ℝ := 1/20 + 73/50*b

def R (z b : ℝ) : ℝ := √(z^2+(1-b)^2)
def P (z b : ℝ) : ℝ := (R z b + z)⁻¹
def corr (b : ℝ) : ℝ := p b * k b * P 10000 b
def F (w : ℝ) : ℝ := 2*w-w^2/2
def H (w b : ℝ) : ℝ :=
  F w - (b+b^2)/100 - k b * P (10000*w) b + corr b

lemma zeroA : (0:ℝ) ∈ A := by norm_num [A]

lemma bounds {b : ℝ} (hb : b ∈ A) :
    0 < p b ∧ p b < 1 ∧ 49/100 < q b ∧ q b < 51/100 ∧ 0 < k b ∧ k b < 2 := by
  obtain ⟨l,h⟩ := hb
  unfold p q k
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

lemma rad {b : ℝ} (hb : b ∈ A) (z : ℝ) :
    0 < R z b ∧ 0 < R z b + z ∧ 0 < P z b := by
  have hr : |z| < R z b := (Real.lt_sqrt (abs_nonneg z)).mpr (by
    rw [sq_abs]
    exact lt_add_of_pos_right _ (sq_pos_of_pos (sub_pos.mpr hb.2)))
  have d : 0 < R z b + z := by linarith [neg_le_abs z]
  exact ⟨lt_of_le_of_lt (abs_nonneg _) hr,d,inv_pos.mpr d⟩

lemma R_le {b z : ℝ} (hb : b ≤ 1) (hz : 0 ≤ z) :
    z ≤ R z b ∧ R z b ≤ z + (1-b) := by
  unfold R
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith),
    Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩⟩

lemma R_one {z : ℝ} (hz : 0 ≤ z) : R z 1 = z := by simp [R,Real.sqrt_sq hz]

lemma P_le {z b : ℝ} (hz : 0 < z) (hb : b ≤ 1) :
    0 < P z b ∧ P z b ≤ (2*z)⁻¹ := by
  have h := (R_le hb hz.le).1
  exact ⟨inv_pos.mpr (by linarith : 0 < R z b+z),
    inv_anti₀ (by positivity : 0 < 2*z) (by linarith : 2*z ≤ R z b + z)⟩

lemma P_bound {z b : ℝ} (hz : 2000 ≤ z) (hb : b ≤ 1) :
    0 < P z b ∧ P z b ≤ 1/4000 ∧ P z 1 - P z b ≤ (1-b)/4000 := by
  have zh : 0 < z := by linarith
  obtain ⟨i,j⟩ := R_le hb zh.le
  have h := P_le zh hb
  refine ⟨h.1,h.2.trans ((inv_le_comm₀ (by positivity) (by norm_num)).mpr
    (by norm_num; linarith)),?_⟩
  have s : (1:ℝ) ≤ R z b+z := by linarith
  have t : 0 ≤ 1-b := by linarith
  have h₁ : 4000 ≤ (R z b+z)*(z+z) := by nlinarith
  unfold P
  rw [R_one zh.le]
  have ht : 0 < R z b+z := by linarith
  have hu : 0 < z+z := by positivity
  field_simp
  linarith [mul_le_mul_of_nonneg_left h₁ t]

lemma Rz {b : ℝ} (hb : b ∈ A) (z : ℝ) :
    HasDerivAt (fun x => R x b) (z / R z b) z := by
  have e : z^2+(1-b)^2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos (sub_pos.mpr hb.2))).ne'
  have h := (((hasDerivAt_id' z).fun_pow 2).add_const ((1-b)^2)).sqrt e
  unfold R
  convert h using 1
  norm_num
  ring

lemma Pz {b : ℝ} (hb : b ∈ A) (z : ℝ) :
    HasDerivAt (fun x => P x b) (-P z b / R z b) z := by
  obtain ⟨l,h,_⟩ := rad hb z
  have d := ((Rz hb z).add (hasDerivAt_id' z)).fun_inv h.ne'
  unfold P
  convert d using 1
  simp only [Pi.add_apply]
  field_simp
  ring

lemma Pzz {b : ℝ} (hb : b ∈ A) (z : ℝ) :
    HasDerivAt (fun x => -P x b / R x b) (1 / R z b ^ 3) z := by
  obtain ⟨l,h,_⟩ := rad hb z
  have d := ((Pz hb z).neg).div (Rz hb z) l.ne'
  convert d using 1
  simp only [Pi.neg_apply]
  unfold P
  field_simp
  ring

lemma Pb {b : ℝ} (hb : b ∈ A) (z : ℝ) :
    HasDerivAt (P z) ((1-b)/R z b * P z b ^ 2) b := by
  obtain ⟨l,h,_⟩ := rad hb z
  have e : z^2+(1-b)^2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos (sub_pos.mpr hb.2))).ne'
  have d := ((((((hasDerivAt_id' b).const_sub 1).fun_pow 2).const_add (z^2)).sqrt e).add_const z).fun_inv h.ne'
  unfold P R
  convert d using 1
  norm_num
  ring

def Hw (w b : ℝ) : ℝ := 2-w - k b * ((-P (10000*w) b / R (10000*w) b)*10000)

lemma HwD {b : ℝ} (hb : b ∈ A) (w : ℝ) :
    HasDerivAt (fun z => H z b) (Hw w b) w := by
  have h := hasDerivAt_id' w
  have l := (h.const_mul 2).sub ((h.fun_pow 2).div_const 2)
  have m := (Pz hb (10000*w)).comp w (h.const_mul 10000)
  have e := ((l.sub_const ((b+b^2)/100)).sub (m.const_mul (k b))).add_const (corr b)
  convert e using 1 <;> try rfl
  unfold Hw
  norm_num

lemma HwEq {b : ℝ} (hb : b ∈ A) :
    deriv (fun z => H z b) = (fun z => Hw z b) :=
  funext fun z => (HwD hb z).deriv

lemma Hww {b : ℝ} (hb : b ∈ A) (w : ℝ) :
    HasDerivAt (deriv (fun z => H z b)) (-1 - k b * (1 / R (10000*w) b^3 * 10000 * 10000)) w := by
  rw [HwEq hb]
  have h := hasDerivAt_id' w
  have m := (Pzz hb (10000*w)).comp w (h.const_mul 10000)
  convert (h.const_sub 2).sub ((m.mul_const 10000).const_mul (k b)) using 1 <;> try rfl
  ring

lemma risk (b : ℝ) (hb : b ∈ A) :
    Differentiable ℝ (fun w => H w b) ∧ Differentiable ℝ (deriv (fun w => H w b)) ∧
      ∀ w, deriv (deriv (fun z => H z b)) w < 0 := by
  refine ⟨fun z => (HwD hb z).differentiableAt,fun z => (Hww hb z).differentiableAt,fun z => ?_⟩
  rw [(Hww hb z).deriv]
  have hr := (rad hb (10000*z)).1
  have hk := (bounds hb).2.2.2.2.1
  exact sub_neg.mpr (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (by positivity))

lemma marg_pos {b : ℝ} (hb : b ∈ A) {z : ℝ} (hz : z ≤ 1) :
    0 < deriv (fun w => H w b) z := by
  rw [HwEq hb]
  unfold Hw
  obtain ⟨l,_,h⟩ := rad hb (10000*z)
  have hk := (bounds hb).2.2.2.2.1
  exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hk.le
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.le)
      l.le) (by norm_num))) (by linarith))

lemma mixed (z : ℝ) : DifferentiableWithinAt ℝ
    (fun q : ℝ × ℝ => deriv (fun w => H w q.2) q.1) (univ ×ˢ A) (z,0) := by
  have hi : (10000*z)^2+(1-(0:ℝ))^2 ≠ 0 := by positivity
  obtain ⟨h₁,h₂,_⟩ := rad zeroA (10000*z)
  have hR : DifferentiableAt ℝ (fun q : ℝ × ℝ => R (10000*q.1) q.2) (z,0) := by
    unfold R
    exact DifferentiableAt.sqrt (by fun_prop) hi
  have hP : DifferentiableAt ℝ (fun q : ℝ × ℝ => P (10000*q.1) q.2) (z,0) :=
    (hR.add (differentiableAt_fst.const_mul 10000)).inv h₂.ne'
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => Hw q.1 q.2) (z,0) := by
    unfold Hw k
    have hE : DifferentiableAt ℝ (fun q : ℝ × ℝ => -P (10000*q.1) q.2 / R (10000*q.1) q.2) (z,0) := by
      simp_rw [div_eq_mul_inv]
      exact hP.neg.mul (hR.inv h₁.ne')
    exact (by fun_prop : DifferentiableAt ℝ (fun q : ℝ × ℝ => 2-q.1) (z,0)).sub
      ((by fun_prop : DifferentiableAt ℝ (fun q : ℝ × ℝ => 1/20 + 73/50*q.2) (z,0)).mul
        (hE.mul_const 10000))
  exact hd.differentiableWithinAt.congr (fun _ h => congrFun (HwEq h.2) _) (congrFun (HwEq zeroA) _)

lemma pD (b : ℝ) : HasDerivAt p (1/4) b :=
  ((hasDerivAt_id' b).const_add 3).div_const 4

lemma qD (b : ℝ) : HasDerivAt q (1/1000) b :=
  ((hasDerivAt_id' b).div_const 1000).const_add (1/2)

lemma kD (b : ℝ) : HasDerivAt k (73/50) b := by
  have h := (((hasDerivAt_id' b).const_mul (73/50)).const_add (1/20))
  rw [mul_one] at h
  exact h

def dP (z b : ℝ) : ℝ := (1-b)/R z b * P z b ^ 2
def dC (b : ℝ) : ℝ :=
  ((1/4)*k b + p b*(73/50))*P 10000 b + p b*k b*dP 10000 b

lemma dP_nn {b : ℝ} (hb : b ∈ A) (z : ℝ) : 0 ≤ dP z b :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hb.2.le) (rad hb _).1.le) (sq_nonneg _)

lemma small_correction {b : ℝ} (hb : b ∈ A) : dC b ≤ 1/1000 := by
  obtain ⟨p0,p1,_,_,k0,k1⟩ := bounds hb
  obtain ⟨c0,c1,_⟩ := P_bound (z:=10000) (by norm_num) hb.2.le
  have e : 1-b ≤ R 10000 b := Real.le_sqrt_of_sq_le (by nlinarith)
  have h : dP 10000 b ≤ 1/16000000 := by
    have hi := (div_le_one (rad hb 10000).1).mpr e
    unfold dP
    nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (P 10000 b))]
  have f : 1/4*k b + p b*(73/50) ≤ 2 := by linarith
  have g : p b*k b ≤ 2 := by nlinarith
  unfold dC
  linarith [mul_le_mul_of_nonneg_right f c0.le,mul_le_mul_of_nonneg_right g (dP_nn hb 10000)]

lemma Hd {b : ℝ} (hb : b ∈ A) (u : ℝ) :
    HasDerivAt (H u)
      (-(1+2*b)/100 - (73/50*P (10000*u) b + k b*dP (10000*u) b) + dC b) b := by
  have t := hasDerivAt_id' b
  have l := ((t.add (t.fun_pow 2)).div_const 100).const_sub (F u)
  have v := (kD b).mul (Pb hb (10000*u))
  have c := ((pD b).mul (kD b)).mul (Pb hb 10000)
  convert (l.sub v).add c using 1 <;> try rfl
  unfold dP dC
  norm_num [dP]
  ring

lemma Hdec (u : ℝ) (b : ℝ) (hb : b ∈ A) :
    DifferentiableWithinAt ℝ (H u) A b ∧ derivWithin (H u) A b < 0 := by
  refine ⟨(Hd hb u).differentiableAt.differentiableWithinAt,?_⟩
  have ha : A ∈ 𝓝 b := isOpen_Ioo.mem_nhds hb
  rw [(Hd hb u).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_of_mem_nhds ha)]
  linarith [small_correction hb,hb.1,(rad hb (10000*u)).2.2,
    mul_nonneg (bounds hb).2.2.2.2.1.le (dP_nn hb (10000*u))]

lemma corr_bd {b : ℝ} (hb : b ∈ A) : 0 ≤ corr b ∧ corr b ≤ 1/2000 ∧ corr b ≤ corr 1 := by
  obtain ⟨p0,p1,_,_,k0,k1⟩ := bounds hb
  obtain ⟨c0,c1,_⟩ := P_bound (z:=10000) (by norm_num) hb.2.le
  have pk : p b*k b ≤ k b := by nlinarith
  have pk' : k b ≤ p 1*k 1 := by unfold p k; linarith [hb.2]
  have hi : P 10000 b ≤ P 10000 1 := by
    have h := (P_le (by norm_num : (0:ℝ) < 10000) hb.2.le).2
    unfold P at *
    rw [R_one (by norm_num)]
    convert h using 2
    norm_num
  unfold corr
  refine ⟨by positivity,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right (pk.trans k1.le) c0.le]
  · exact mul_le_mul (pk.trans pk') hi c0.le (by unfold p k; norm_num)

lemma H_upper {b : ℝ} (hb : b ∈ A) (u : ℝ) : H u b ≤ F u + 1/100 := by
  unfold H
  linarith [hb.1,sq_nonneg b,(corr_bd hb).2.1,
    mul_pos (bounds hb).2.2.2.2.1 (rad hb (10000*u)).2.2]

lemma H_low {b u : ℝ} (hb : b ∈ A) (hu : u ≤ 1/100) : H u b ≤ 3/100 := by
  have h := H_upper hb u
  unfold F at h
  linarith [sq_nonneg u]

lemma H_small {b u : ℝ} (hb : b ∈ A) (hu : u ≤ 1/5) : H u b ≤ 41/100 := by
  have h := H_upper hb u
  unfold F at h
  linarith [sq_nonneg u]

lemma H_top {b u : ℝ} (hb : b ∈ A) (hu : u ≤ 101/100) : H u b ≤ 31/20 := by
  have h := H_upper hb u
  unfold F at h
  nlinarith [sq_nonneg (u-1)]

lemma H_floor {b u : ℝ} (hb : b ∈ A) (hu : 1/5 < u) (hu' : u ≤ 101/100) :
    3/10 ≤ H u b := by
  have hF : 19/50 ≤ F u := by unfold F; nlinarith
  have hC := (corr_bd hb).1
  have hp := (P_bound (show 2000 ≤ 10000*u by linarith) hb.2.le).2.1
  have kh := (bounds hb).2.2.2.2.2.le
  have bd : k b * P (10000*u) b ≤ 2*(1/4000) :=
    mul_le_mul kh hp (rad hb _).2.2.le (by norm_num)
  unfold H
  nlinarith [hb.1,hb.2]

lemma H_loss {b u : ℝ} (hb : b ∈ A) (hu : 1/5 < u) :
    H u b ≤ H u 1 + (1-b)/25 := by
  obtain ⟨l,up,delta⟩ := P_bound (show 2000 ≤ 10000*u by linarith) hb.2.le
  have hb' := hb.2
  have hd : k 1 * P (10000*u) 1 - k b * P (10000*u) b ≤ (1-b)/1000 := by
    unfold k
    linarith [mul_le_mul_of_nonneg_left up (sub_nonneg.mpr hb'.le)]
  unfold H
  nlinarith [(corr_bd hb).2.2,sq_nonneg (b-1)]

lemma P_cont {z : ℝ} (hz : 0 < z) : ContinuousAt (P z) 1 := by
  have h : ContinuousAt (R z) 1 := by unfold R; fun_prop
  have hp : R z 1 + z ≠ 0 := by rw [R_one hz.le]; positivity
  exact (h.add_const z).inv₀ hp

lemma H_cont {u : ℝ} (hu : 0 < u) : ContinuousAt (H u) 1 := by
  have cp := P_cont (by norm_num : (0:ℝ) < 10000)
  have cu := P_cont (show 0 < 10000*u by positivity)
  unfold H corr p k
  fun_prop

end HolmstromRefutations.R1
end
