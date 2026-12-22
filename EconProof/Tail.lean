module

public import EconProof.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Countably many outputs, logarithmic preferences above the floor, and locally
finite probes accumulating at the excluded upper action endpoint. -/
open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.P3
set_option maxHeartbeats 800000

open Real

def U (w : ℝ) := if w ≤ 1 then (w-1)-(w-1)^2/2 else log w
def DU (w : ℝ) := if w ≤ 1 then 2-w else w⁻¹
def DDU (w : ℝ) := if w ≤ 1 then -1 else -1/w^2

lemma glue {f g : ℝ → ℝ} {a b d : ℝ} (e : f a = g a)
    (hl : b ≤ a → HasDerivAt f d b) (hr : a ≤ b → HasDerivAt g d b) :
    HasDerivAt (fun x => if x ≤ a then f x else g x) d b := by
  rcases lt_trichotomy b a with h|rfl|h
  · apply (hl h.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx using ite_eq_left hx.le
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a:=b)]
    apply HasDerivWithinAt.union
    · exact (hl le_rfl).hasDerivWithinAt.congr (fun x hx => ite_eq_left hx) (ite_eq_left le_rfl)
    · refine (hr le_rfl).hasDerivWithinAt.congr ?_ (by simpa using e)
      intro x hx
      rcases (show b ≤ x from hx).eq_or_lt with rfl|ht
      · simp [e]
      · exact ite_eq_right ht.not_ge
  · apply (hr h.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx using ite_eq_right hx.not_ge

lemma UD (w : ℝ) : HasDerivAt U (DU w) w := by
  apply glue (by norm_num)
  · intro h
    rw [DU,ite_eq_left h]
    have D := (hasDerivAt_id' w).sub_const (1:ℝ)
    convert! D.sub ((D.pow 2).div_const 2) using 1
    simp; ring
  · intro h
    have e : DU w = w⁻¹ := by
      rcases h.eq_or_lt with rfl|h
      · norm_num [DU]
      · exact ite_eq_right h.not_ge
    rw [e]
    exact hasDerivAt_log (by linarith)

lemma UDD (w : ℝ) : HasDerivAt DU (DDU w) w := by
  apply glue (by norm_num)
  · intro h
    rw [DDU, ite_eq_left h]
    exact (hasDerivAt_id' w).const_sub 2
  · intro h
    have e : DDU w = -1/w^2 := by
      rcases h.eq_or_lt with rfl|h
      · norm_num [DDU]
      · exact ite_eq_right h.not_ge
    rw [e]
    exact (hasDerivAt_id' w).inv (by dsimp; linarith)

lemma Ulog {w : ℝ} (h : 1 ≤ w) : U w = log w := by
  rcases h.eq_or_lt with rfl|h
  · norm_num [U]
  · exact ite_eq_right h.not_ge

lemma derivU : deriv U = DU := funext fun w => (UD w).deriv
lemma risk : Differentiable ℝ U ∧ Differentiable ℝ (deriv U) ∧
    ∀ w, deriv (deriv U) w < 0 := by
  rw [derivU]
  refine ⟨fun w => (UD w).differentiableAt, fun w => (UDD w).differentiableAt,fun w => ?_⟩
  rw [(UDD w).deriv,DDU]
  split_ifs with h
  · norm_num
  · exact div_neg_of_neg_of_pos (by norm_num) (pow_pos (by linarith : 0 < w) _)

lemma tangent {w v : ℝ} (hw : 1 ≤ w) (hv : 1 ≤ v) :
    v + v * (U w - U v) ≤ w := by
  have p : 0 < v := by linarith
  have q : 0 < w := by linarith
  have e := log_le_sub_one_of_pos (div_pos q p)
  rw [log_div q.ne' p.ne'] at e
  rw [Ulog hw,Ulog hv]
  linarith [(le_div_iff₀ p).mp (show log w - log v + 1 ≤ w / v by linarith)]

def l : ℝ := log 2
lemma l_bounds : 1/2 < l ∧ l ≤ 1 := by
  unfold l; constructor <;> linarith [Real.log_two_gt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
lemma U2 : U 2 = l := Ulog (by norm_num)
lemma U4 : U 4 = 2*l := by
  rw [Ulog (by norm_num),show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num [l]

def A : Set ℝ := Ioo (-1/100) (1/8)
def p (b : ℝ) := 1/2+b
lemma pb {b : ℝ} (hb : b ∈ A) : 0 < p b ∧ p b < 5/8 := by
  unfold p; constructor <;> linarith [hb.1,hb.2]
lemma zero : (0:ℝ) ∈ A := by norm_num [A]
lemma op : IsOpen A := isOpen_Ioo
lemma pd (b : ℝ) : HasDerivAt p 1 b := (hasDerivAt_id' b).const_add _

def gate (a b : ℝ) := if b ≤ a then 0 else (b-a)^3
def dg (a b : ℝ) := if b ≤ a then 0 else 3*(b-a)^2
def ddg (a b : ℝ) := if b ≤ a then 0 else 6*(b-a)
lemma gd (a b : ℝ) : HasDerivAt (gate a) (dg a b) b := by
  apply glue (by simp)
  · intro h; rw [dg,ite_eq_left h]; exact hasDerivAt_const _ _
  · intro h
    have e : dg a b = 3*(b-a)^2 := by
      rcases h.eq_or_lt with rfl|h
      · simp [dg]
      · exact ite_eq_right h.not_ge
    rw [e]; convert! ((hasDerivAt_id' b).sub_const a).pow 3 using 1; norm_num
lemma gdd (a b : ℝ) : HasDerivAt (dg a) (ddg a b) b := by
  apply glue (by simp)
  · intro h; rw [ddg,ite_eq_left h]; exact hasDerivAt_const _ _
  · intro h
    have e : ddg a b = 6*(b-a) := by
      rcases h.eq_or_lt with rfl|h
      · simp [ddg]
      · exact ite_eq_right h.not_ge
    rw [e]; convert! (((hasDerivAt_id' b).sub_const a).pow 2).const_mul 3 using 1
    norm_num; ring
lemma dg_nn (a b : ℝ) : 0 ≤ dg a b := by unfold dg; split_ifs <;> positivity
lemma gate_nn (a b : ℝ) : 0 ≤ gate a b := by
  unfold gate; split_ifs with h
  · exact le_rfl
  · exact (pow_pos (sub_pos.mpr (not_le.mp h)) 3).le
lemma small_gate {a b : ℝ} (ha : 0 ≤ a) (hb : b ∈ A) : gate a b ≤ 1/512 := by
  unfold gate; split_ifs with h
  · norm_num
  · exact (pow_le_pow_left₀ (by linarith : 0 ≤ b-a) (by linarith [hb.2] : b-a ≤ 1/8) 3).trans
      (by norm_num)

/-- Every output is finite. The two laws have radically different first moments. -/
def r (n : ℕ) : ℝ := (1/2)^n
def T (n : ℕ) : ℝ := (2^n)^6
def B : ℝ := 1000000000
def X (n : ℕ) := exp (B + T n)
def Q (n : ℕ) := exp (-T n)
def L (n : ℕ) := Q n / (1000*X n)
def δ (n : ℕ) := r n/2
def g (n : ℕ) := (1-δ n)*(B+T n)
def excess (n : ℕ) := g n - 2*l

lemma rp (n : ℕ) : 0 < r n := by unfold r; positivity
lemma ru (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma ri (n : ℕ) : r n * 2^n = 1 := by unfold r; rw [← mul_pow]; norm_num
lemma dp (n : ℕ) : 0 < δ n := half_pos (rp n)
lemma du (n : ℕ) : δ n ≤ 1/2 := by unfold δ; linarith [ru n]
lemma Tp (n : ℕ) : 1 ≤ T n := one_le_pow₀ (one_le_pow₀ (by norm_num))
lemma Xlarge (n : ℕ) : 1000000000 ≤ X n := by
  unfold X B; linarith [Real.add_one_le_exp (1000000000 + T n), Tp n]
lemma Xinj : Function.Injective X := by
  have h : StrictMono X := by
    intro i j hij
    exact Real.exp_lt_exp.mpr (add_lt_add_right
      (pow_lt_pow_left₀ (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) hij)
      (by positivity) (by decide : (6:ℕ) ≠ 0)) _)
  exact h.injective
lemma qp (n : ℕ) : 0 < Q n := exp_pos _
lemma lp (n : ℕ) : 0 < L n :=
  div_pos (qp _) (mul_pos (by norm_num) (exp_pos _))
lemma qx (n : ℕ) : Q n * X n = exp B := by
  rw [Q,X,← Real.exp_add]; ring_nf
lemma lx (n : ℕ) : L n * X n = Q n / 1000 := by
  have h : 0 < X n := exp_pos _
  unfold L; field_simp
lemma lq (n : ℕ) : L n ≤ Q n := by nlinarith [lx n,lp n,qp n,Xlarge n]
lemma g_bound (n : ℕ) : 400000000 ≤ excess n ∧ excess n ≤ B+T n := by
  unfold excess g B
  constructor <;> nlinarith [dp n,du n,Tp n,l_bounds.1,l_bounds.2]
lemma q_bound (n : ℕ) : Q n ≤ r n ∧ Q n*T n ≤ 2*r n := by
  have hu : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have ht : (2:ℝ)^n ≤ T n := le_self_pow₀ hu (by decide : (6:ℕ) ≠ 0)
  have h := quadratic_le_exp_of_nonneg (show 0 ≤ T n by linarith)
  rw [Q,exp_neg]
  have ep := exp_pos (T n)
  constructor
  · rw [inv_le_iff_one_le_mul₀ ep]
    nlinarith [ri n,rp n, sq_nonneg (T n),mul_le_mul_of_nonneg_left
      (show (2:ℝ)^n ≤ exp (T n) by linarith [sq_nonneg (T n)]) (rp n).le]
  · rw [inv_mul_le_iff₀ ep]
    have hrt : 1 ≤ r n * T n := by nlinarith [ri n,rp n]
    nlinarith [rp n, mul_le_mul_of_nonneg_left h (rp n).le,
      mul_le_mul_of_nonneg_right hrt (by linarith : 0 ≤ T n)]
lemma rs : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
lemma rt : ∑' n, r n = 2 := by
  unfold r; rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
lemma qs : Summable Q := rs.of_nonneg_of_le (fun n => (qp n).le) (fun n => (q_bound n).1)
lemma ls : Summable L := qs.of_nonneg_of_le (fun n => (lp n).le) lq
lemma lxs : Summable (fun n => L n * X n) := by
  simp_rw [lx]; exact qs.div_const _
lemma qts : Summable (fun n => Q n * (B+T n)) := by
  simp_rw [mul_add]
  exact (qs.mul_right B).add ((rs.mul_left 2).of_nonneg_of_le
    (fun n => mul_nonneg (qp _).le (by linarith [Tp n])) (fun n => (q_bound n).2))
lemma lts : Summable (fun n => L n * (B+T n)) := by
  have h (n : ℕ) : 0 ≤ B + T n := by unfold B; linarith [Tp n]
  exact qts.of_nonneg_of_le (fun n => mul_nonneg (lp _).le (h n))
    (fun n => mul_le_mul_of_nonneg_right (lq n) (h n))
def qt := ∑' n, Q n
def ltMass := ∑' n, L n
def mean := (1-ltMass)*10 + ∑' n, L n * X n
def k := 2*(mean-5)
lemma qrange : 0 ≤ qt ∧ qt ≤ 2 :=
  ⟨tsum_nonneg fun n => (qp n).le,(qs.tsum_le_tsum (fun n => (q_bound n).1) rs).trans rt.le⟩
lemma lrange : 0 ≤ ltMass ∧ ltMass ≤ 1/500 := by
  refine ⟨tsum_nonneg fun n => (lp n).le,?_⟩
  have h := ls.tsum_le_tsum (g:=fun n => Q n/1000)
    (fun n => by nlinarith [lx n,lp n,Xlarge n]) (qs.div_const _)
  rw [tsum_div_const] at h
  unfold ltMass; linarith [show (∑' n, Q n) ≤ 2 from qrange.2]
lemma mean_eq : mean = (1-ltMass)*10 + qt/1000 := by
  unfold mean qt; simp_rw [lx]; rw [tsum_div_const]
lemma krange : 9 ≤ k ∧ k ≤ 11 := by
  unfold k; rw [mean_eq]; constructor <;> linarith [lrange.1,lrange.2,qrange.1,qrange.2]

end HolmstromRefutations.P3
