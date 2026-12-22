import Rubinstein.Lecture04.Differentiability
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A smooth ordinal flattening of a strict wedge (L04-C12)

The preference at (1,1) has a nonconvex cone of non-improvements. The radial
singularity is erased from the utility's first derivative by an odd cube.
-/

open Filter Topology Rubinstein.Lecture01 Rubinstein.Lecture02 Rubinstein.Lecture04

noncomputable section
namespace HolmstromRefutations.L04

abbrev Bundle := ↥(nonnegOrthant 2)

def rad (p q : ℝ) : ℝ := √(p^2 + q^2)
def score (θ p q : ℝ) : ℝ := 2*(p+q) - θ*rad p q

def util (θ : ℝ) (x : Bundle) : ℝ := score θ (x.val 0-1) (x.val 1-1) ^ 3

def pref (θ : ℝ) : WeakPreference Bundle where
  rel x y := util θ y ≤ util θ x
  refl _ := le_rfl
  complete x y _ := le_total (util θ y) (util θ x)
  trans _ _ _ h k := k.trans h

theorem rep (θ : ℝ) : Represents (pref θ) (util θ) := fun _ _ => Iff.rfl

lemma cube : Odd 3 := ⟨1,rfl⟩

lemma rad_sq (p q : ℝ) : rad p q ^ 2 = p^2+q^2 := Real.sq_sqrt (by positivity)

lemma rad_nn (p q : ℝ) : 0 ≤ rad p q := Real.sqrt_nonneg _

lemma rad_mul (p q t : ℝ) : rad (t*p) (t*q) = |t| * rad p q := by
  unfold rad
  rw [mul_pow,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

lemma rad_add (p q u v : ℝ) : rad (p+u) (q+v) ≤ rad p q + rad u v := by
  have hp := rad_nn p q
  have hu := rad_nn u v
  have h : p*u+q*v ≤ rad p q * rad u v := by
    apply le_trans (le_abs_self _)
    rw [← abs_of_nonneg (mul_nonneg hp hu),← sq_le_sq,mul_pow,rad_sq,rad_sq]
    nlinarith [sq_nonneg (p*v-q*u)]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg hp hu,by nlinarith [rad_sq p q, rad_sq u v]⟩

lemma scale_pos (θ p q t : ℝ) (ht : 0 < t) :
    score θ (t*p) (t*q) = t*score θ p q := by
  unfold score
  rw [rad_mul,abs_of_pos ht]
  ring

lemma score_add {θ : ℝ} (hθ : 0 ≤ θ) (p q u v : ℝ) :
    score θ p q + score θ u v ≤ score θ (p+u) (q+v) := by
  unfold score
  linarith only [mul_le_mul_of_nonneg_left (rad_add p q u v) hθ]

theorem strongly_increasing {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ < 2) :
    IsStronglyIncreasingOnOrthant (util θ) := by
  intro x y hxy ne
  have a : 0 ≤ x.val 0-y.val 0 := sub_nonneg.mpr (hxy 0)
  have b : 0 ≤ x.val 1-y.val 1 := sub_nonneg.mpr (hxy 1)
  have pos : 0 < x.val 0-y.val 0+(x.val 1-y.val 1) := by
    by_contra! hh
    apply ne
    apply Subtype.ext
    funext i
    fin_cases i <;> simp <;> linarith
  have L : rad (x.val 0-y.val 0) (x.val 1-y.val 1) ≤ x.val 0-y.val 0+(x.val 1-y.val 1) :=
    Real.sqrt_le_iff.mpr ⟨pos.le,by nlinarith [mul_nonneg a b]⟩
  have gain : 0 < score θ (x.val 0-y.val 0) (x.val 1-y.val 1) := by
    unfold score
    linarith only [mul_le_mul_of_nonneg_left L hθ,mul_lt_mul_of_pos_right ht pos]
  have z := score_add hθ (x.val 0-y.val 0) (x.val 1-y.val 1) (y.val 0-1) (y.val 1-1)
  rw [show x.val 0-y.val 0+(y.val 0-1) = x.val 0-1 by ring,
      show x.val 1-y.val 1+(y.val 1-1) = x.val 1-1 by ring] at z
  apply cube.strictMono_pow
  linarith

theorem quasiconcave {θ : ℝ} (hθ : 0 ≤ θ) : IsQuasiconcaveOnOrthant (util θ) := by
  intro x a b t ht ht' ha hb
  unfold util at *
  have u := cube.pow_le_pow.mp ha
  have v := cube.pow_le_pow.mp hb
  have k := sub_pos.mpr ht'
  have l := score_add hθ (t*(a.val 0-1)) (t*(a.val 1-1))
    ((1-t)*(b.val 0-1)) ((1-t)*(b.val 1-1))
  rw [scale_pos _ _ _ _ ht,scale_pos _ _ _ _ k] at l
  apply cube.pow_le_pow.mpr
  dsimp only [convexCombination]
  rw [show t*a.val 0+(1-t)*b.val 0-1=t*(a.val 0-1)+(1-t)*(b.val 0-1) by ring,
      show t*a.val 1+(1-t)*b.val 1-1=t*(a.val 1-1)+(1-t)*(b.val 1-1) by ring]
  linarith only [mul_le_mul_of_nonneg_left u ht.le,mul_le_mul_of_nonneg_left v k.le,l]

def component (θ p q z : ℝ) : ℝ :=
  3 * (score θ p q)^2 * (2 - θ*z / rad p q)

def grad (θ : ℝ) (x : Bundle) (k : Fin 2) : ℝ :=
  component θ (x.val 0-1) (x.val 1-1) (x.val k-1)

lemma flat (θ u v : ℝ) :
    HasDerivAt (fun t : ℝ => score θ (t*u) (t*v) ^ 3) 0 0 := by
  let C := |2*(u+v)| + |θ * rad u v|
  have bound : ∀ t : ℝ, |score θ (t*u) (t*v)| ≤ |t| * C := by
    intro t
    unfold score C
    refine (abs_sub _ _).trans ?_
    rw [rad_mul,show 2*(t*u+t*v) = t*(2*(u+v)) by ring,
        show θ*(|t| * rad u v) = |t| * (θ*rad u v) by ring,
        abs_mul,abs_mul |t|,abs_abs,mul_add |t|]
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun t : ℝ => t^2 * C^3) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0)).pow 2).mul_const (C^3))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have eq : score θ (0*u) (0*v) = 0 := by simp [score,rad]
  simp only [zero_add,eq,zero_pow (by decide : 3 ≠ 0),sub_zero,smul_eq_mul,
    Real.norm_eq_abs,abs_mul,abs_inv,abs_pow]
  rw [inv_mul_le_iff₀ (abs_pos.mpr ht0)]
  have h := pow_le_pow_left₀ (abs_nonneg _) (bound t) 3
  rw [mul_pow] at h
  convert h using 1
  rw [show |t|^3 = |t| * |t|^2 by ring,sq_abs]
  ring

lemma line (θ p q u v : ℝ) :
    HasDerivAt (fun t : ℝ => score θ (p+t*u) (q+t*v) ^ 3)
      (u * component θ p q p + v * component θ p q q) 0 := by
  by_cases h : p^2+q^2 = 0
  · have hp : p = 0 := by nlinarith [sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p]
    subst p q
    have hc : component θ 0 0 0 = 0 := by simp [component,score,rad]
    simpa only [hc,zero_add,mul_zero] using flat θ u v
  have dp := (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add p)
  have dq := (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add q)
  have dr := ((dp.fun_pow 2).add (dq.fun_pow 2)).sqrt (by simpa)
  have ds := (((dp.add dq).const_mul 2).sub (dr.const_mul θ)).fun_pow 3
  unfold component score rad
  convert ds using 1 <;> try rfl
  norm_num
  ring

theorem gradient (θ : ℝ) : HasGradientField (util θ) (grad θ) := by
  intro x d η hη
  have hl := (line θ (x.val 0-1) (x.val 1-1) (d 0) (d 1)).tendsto_slope_zero
  obtain ⟨δ,hδ,lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl η hη
  refine ⟨δ,hδ,fun t ht ht' _ => ?_⟩
  specialize lim (x:=t) ht (by simpa [Real.dist_eq])
  simp only [Real.dist_eq,smul_eq_mul,zero_add,zero_mul,add_zero] at lim
  simp only [util,grad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_two]
  rw [show x.val 0+t*d 0-1 = x.val 0-1+t*d 0 by ring,
      show x.val 1+t*d 1-1 = x.val 1-1+t*d 1 by ring, div_eq_inv_mul]
  exact lim

def apex : Bundle := ⟨fun _ => 1,fun _ => zero_le_one⟩

lemma apex_feasible (d : Fin 2 → ℝ) : IsFeasibleDirection apex d := by
  let B := 1 + |d 0| + |d 1|
  have hb : 0 < B := by unfold B; positivity
  refine ⟨1/B,by positivity,fun t ht ht' i => ?_⟩
  have hi : -d i ≤ B := by
    unfold B
    fin_cases i <;> simp <;> linarith [neg_le_abs (d 0),neg_le_abs (d 1),
      abs_nonneg (d 0),abs_nonneg (d 1)]
  have hm := mul_le_mul_of_nonneg_left hi ht.le
  change 0 ≤ 1 + t*d i
  linarith [(lt_div_iff₀ hb).mp ht']

lemma ray (θ : ℝ) (d : Fin 2 → ℝ) :
    d ∈ improvementDirSet (pref θ) apex ↔ 0 < score θ (d 0) (d 1) := by
  have test : ∀ t : ℝ, 0 < t → ∀ h : apex.val + t • d ∈ nonnegOrthant 2,
      (pref θ).Strict ⟨_,h⟩ apex ↔ 0 < score θ (d 0) (d 1) := by
    intro t ht h
    rw [aux_strict_iff_gt _ _ (rep θ)]
    change score θ (1-1) (1-1) ^ 3 < score θ (1+t*d 0-1) (1+t*d 1-1) ^ 3 ↔ _
    rw [cube.pow_lt_pow,add_sub_cancel_left,add_sub_cancel_left,scale_pos _ _ _ _ ht]
    have hz : score θ (1-1) (1-1) = 0 := by simp [score,rad]
    rw [hz,mul_pos_iff_of_pos_left ht]
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨hf,hg⟩ := h (r/2) (by linarith) (by linarith)
    exact (test _ (by linarith) hf).mp hg
  · intro h
    obtain ⟨r,hr,k⟩ := apex_feasible d
    exact ⟨r,hr,fun t ht ht' => ⟨k t ht ht',(test t ht _).mpr h⟩⟩

lemma no_price {θ : ℝ} (hp : 0 < θ) (ht : θ < 2) :
    ¬ (pref θ).IsDifferentiableAt apex := by
  rintro ⟨v,hv⟩
  let K := 2/θ
  have hk : 0 < K := by unfold K; positivity
  have he : θ*K=2 := mul_div_cancel₀ _ hp.ne'
  have test : ∀ p q : ℝ,
      0 < p * (v apex).val 0 + q * (v apex).val 1 ↔ 0 < score θ p q := by
    intro p q
    have h := ray θ ![p,q]
    rw [hv] at h
    exact (and_iff_right (apex_feasible ![p,q])).symm.trans (by
      simpa [valueEvalSet,linearValue,Fin.sum_univ_two] using h)
  have rev : ∀ p q : ℝ, p+q=1 → K^2 ≤ p^2+q^2 →
      p * (v apex).val 0 + q * (v apex).val 1 ≤ 0 := by
    intro p q h h'
    apply le_of_not_gt
    rw [test]
    have hrad : K ≤ rad p q := by nlinarith [rad_sq p q,rad_nn p q]
    unfold score
    linarith [mul_le_mul_of_nonneg_left hrad hp.le]
  have h1 := rev (1+K) (-K) (by ring) (by nlinarith)
  have h2 := rev (-K) (1+K) (by ring) (by nlinarith)
  have h3 : 0 < score θ 1 1 := by
    have hrad : rad 1 1 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    unfold score
    linarith [mul_le_mul_of_nonneg_left hrad hp.le]
  linarith [(test 1 1).mpr h3]

theorem differentiable_zero : (pref 0).IsDifferentiable := by
  intro x
  refine ⟨fun _ => apex,?_⟩
  ext d
  have e : ∀ t : ℝ, 0 < t → ∀ h : x.val + t • d ∈ nonnegOrthant 2,
      (pref 0).Strict ⟨_,h⟩ x ↔ 0 < linearValue d apex := by
    intro t ht h
    rw [aux_strict_iff_gt _ _ (rep 0)]
    unfold util
    rw [gt_iff_lt,cube.pow_lt_pow]
    simp only [score,zero_mul,sub_zero,linearValue,apex,Fin.sum_univ_two,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,mul_one]
    constructor
    · intro h'
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hn]
    · intro h'
      linarith [mul_pos ht h']
  constructor
  · intro h
    refine ⟨aux_isFeasibleDirection_of_mem_improvementDirSet _ _ _ h,?_⟩
    obtain ⟨r,hr,k⟩ := h
    obtain ⟨hf,hg⟩ := k (r/2) (by linarith) (by linarith)
    exact (e _ (by linarith) hf).mp hg
  · rintro ⟨⟨r,hr,k⟩,h⟩
    exact ⟨r,hr,fun t ht ht' => ⟨k t ht ht',(e t ht _).mpr h⟩⟩

/-- Every parameter in this interval meets all four hypotheses. The exact
    preference-differentiability locus is the single point zero. -/
theorem wedge_iff {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ < 2) :
    Represents (pref θ) (util θ) ∧ IsDifferentiableUtility (util θ) ∧
    IsStronglyIncreasingOnOrthant (util θ) ∧ IsQuasiconcaveOnOrthant (util θ) ∧
    ((pref θ).IsDifferentiable ↔ θ = 0) := by
  refine ⟨rep θ,⟨grad θ,gradient θ⟩,strongly_increasing hθ ht,quasiconcave hθ,?_,?_⟩
  · intro h
    by_contra bad
    exact no_price (lt_of_le_of_ne hθ (Ne.symm bad)) ht (h apex)
  · rintro rfl
    exact differentiable_zero

theorem residue_false :
    ¬ (∀ {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ)
      (g : ↥(nonnegOrthant K) → (Fin K → ℝ)), HasGradientField u g →
      Represents w u → IsStronglyIncreasingOnOrthant u → IsQuasiconcaveOnOrthant u →
      ∀ x : ↥(nonnegOrthant K), (∑ k, x.val k * g x k) = 0 → (¬ ∀ k, x.val k = 0) →
      ∃ v : ↥(nonnegOrthant K), improvementDirSet w x = valueEvalSet (fun _ => v) x) := by
  intro h
  obtain ⟨v,hv⟩ := h (pref 1) (util 1) (grad 1) (gradient 1) (rep 1)
    (strongly_increasing (by norm_num) (by norm_num)) (quasiconcave (by norm_num))
    apex (by simp [grad,component,apex,score,rad]) (by simp [apex])
  exact no_price (θ:=1) (by norm_num) (by norm_num) ⟨fun _ => v,hv⟩

theorem L04_C12_false :
    ¬ (∀ {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ),
      Represents w u → IsDifferentiableUtility u → IsStronglyIncreasingOnOrthant u →
      IsQuasiconcaveOnOrthant u → w.IsDifferentiable) := by
  intro h
  exact no_price (θ:=1) (by norm_num) (by norm_num)
    (h (pref 1) (util 1) (rep 1) ⟨_,gradient 1⟩
      (strongly_increasing (by norm_num) (by norm_num)) (quasiconcave (by norm_num)) apex)

/-- A general repair. It suffices to regularize only non-origin zero-stock
    points, and a different ordinal representation can be used there. -/
theorem regularize_residues {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ)
    (g : ↥(nonnegOrthant K) → Fin K → ℝ) (hg : HasGradientField u g)
    (hr : Represents w u) (hi : IsStronglyIncreasingOnOrthant u)
    (hq : IsQuasiconcaveOnOrthant u)
    (repair : ∀ x : ↥(nonnegOrthant K), (¬ ∀ k, x.val k = 0) → (∑ k, x.val k * g x k) = 0 →
      ∃ (v : ↥(nonnegOrthant K) → ℝ) (p : ↥(nonnegOrthant K) → Fin K → ℝ),
        Represents w v ∧ IsStronglyIncreasingOnOrthant v ∧ IsQuasiconcaveOnOrthant v ∧
        HasGradientField v p ∧ 0 < ∑ k, x.val k * p x k) : w.IsDifferentiable := by
  intro x
  by_cases hx : ∀ k, x.val k = 0
  · exact aux_isDifferentiableAt_origin w u hr hi x hx
  have nn : 0 ≤ ∑ k, x.val k * g x k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (x.property k) (aux_gradient_nonneg u g hg hi x k)
  rcases nn.eq_or_lt with h | h
  · obtain ⟨v,p,hr',hi',hq',hg',hp⟩ := repair x hx h.symm
    exact aux_isDifferentiableAt_of_stock_pos w v p hg' hr' hi' hq' x hp
  · exact aux_isDifferentiableAt_of_stock_pos w u g hg hr hi hq x h

end HolmstromRefutations.L04
end
