module

public import EconProof.Regular

@[expose] public section

/-! Global payoff-only optimality on the light side. IC fixes the slope of
expected gross utility; IR then bounds both conditional utility levels below.
Two log tangents, at 2 and 4, price those bounds without a relaxation of IC. -/
open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.P3
set_option maxHeartbeats 800000

lemma tsum_tail {b : ℝ} (hb : b ∈ A) : Summable (tail b) := by
  simpa only [finite,oneSeq,mul_one] using tail_finite hb (finite_one ls) (finite_one qs)
lemma tail_sum {b : ℝ} (hb : b ∈ A) : mass b + main b + ∑' n, tail b n = 1 := by
  simpa only [moment,oneSeq,mul_one] using sum_mass hb
lemma gross_split {σ : Rule} {b : ℝ} (hb : b ∈ A) (h : box σ)
    (h3 : gross σ (3,y false) = l) (h10 : gross σ (10,y false) = 2*l)
    {v : ℕ → ℝ} (hv : avg (gross σ) = fun n => 2*l + v n)
    (hs : finite (tail b) v) :
    M.agentEU σ b = M.Hbar - k*b^2/2 - scan excess b - fee * gate brake b
      + moment (tail b) v := by
  rw [agent_eq h hb,E,val,h3,h10,hv]
  have eq : moment (tail b) (fun n => 2*l + v n) =
      (∑' n, tail b n)*(2*l) + moment (tail b) v := by
    unfold moment; simp_rw [mul_add]; rw [((tsum_tail hb).mul_right _).tsum_add hs,tsum_mul_right]
  rw [eq,show (∑' n, tail b n) = 1-(mass b + main b) by linarith [tail_sum hb]]
  change _ = l+l/2 - _ - _ - _ + _
  unfold cost mass p extra; ring
lemma s3 : s 3 = 2 := ite_eq_left rfl
lemma s10 : s 10 = 4 := ite_eq_right (by norm_num)
lemma base_g (b : ℝ) (hb : b ∈ A) :
    M.agentEU base b = M.Hbar - k*b^2/2 - scan excess b - fee * gate brake b := by
  have e : avg (gross base) = fun n => 2*l + (fun _ : ℕ => (0:ℝ)) n := by
    rw [show gross base = (fun z => U (s z.1)) from rfl,avg_pay (fun x => U (s x))]
    simp [sX,U4]
  have f : finite (tail b) (fun _ => 0) := by simp [finite]
  rw [gross_split hb base_box (by simp [gross,base,payoffOnly,s3,U2])
    (by simp [gross,base,payoffOnly,s10,U4]) e f]
  simp [moment]
lemma base_zero : M.agentEU base 0 = M.Hbar := by
  rw [base_g _ zero,scan_zero _ (by norm_num)]; norm_num [gate,brake]
lemma base_bound {b : ℝ} (hb : b ∈ A) :
    M.agentEU base b + b^2 ≤ M.agentEU base 0 := by
  rw [base_zero,base_g _ hb]
  nlinarith [scan_nn excess_nn b,mul_nonneg fee_pos.le (gate_nn brake b),krange.1,sq_nonneg b]
lemma opt : IsArgmax (M.agentEU base) M.A 0 :=
  ⟨zero,fun b hb => by linarith [base_bound hb,sq_nonneg b]⟩
lemma unique (b : ℝ) (hb : IsArgmax (M.agentEU base) M.A b) : b = 0 := by
  nlinarith [hb.2 0 zero,base_bound hb.1]
lemma sep : M.AgentChoiceWellSeparated s 0 := by
  intro ε hε
  refine ⟨ε^2,by positivity,fun b hb h => ?_⟩
  rw [sub_zero] at h
  have e := pow_le_pow_left₀ hε.le h 2
  rw [sq_abs] at e
  exact (add_le_add_right e _).trans (base_bound hb)
lemma growth : M.AgentChoiceQuadraticGrowth s 0 :=
  ⟨1,zero_lt_one,1,zero_lt_one, fun b hb _ => by simpa [base] using base_bound hb⟩
lemma lower : M.AgentChoiceQuadraticLowerBound s 0 := by
  refine ⟨k/2,by linarith [krange.1],onset,o0,fun b hb h => ?_⟩
  rw [sub_zero] at h
  have he := (le_abs_self b).trans h
  have hu : b ≤ 3/32 := he.trans (by norm_num [onset])
  have hj : b ≤ brake := he.trans (by norm_num [brake,onset])
  change M.agentEU base 0 - k/2*(b-0)^2 ≤ M.agentEU base b
  rw [base_zero,base_g _ hb,scan_zero _ hu,gate,ite_eq_left hj]; linarith
lemma prof_high {t : ℝ → ℝ} (h : box (payoffOnly t)) :
    light (profit (payoffOnly t) (10,y false)) (avg (profit (payoffOnly t))) =
      mean - light (t 10) (fun n => t (X n)) := by
  have ht : Summable (fun n => L n * t (X n)) := by
    have he (n : ℕ) : t (X n) ∈ Icc 1 (X n) := (((ae _).mp h).2 n).1
    exact lxs.of_nonneg_of_le (fun n => mul_nonneg (lp n).le (by linarith [(he n).1]))
      (fun n => mul_le_mul_of_nonneg_left (he n).2 (lp n).le)
  rw [show profit (payoffOnly t) = (fun z : Point => z.1-t z.1) from rfl,
    avg_pay (fun x => x-t x)]
  unfold light mean moment
  simp_rw [mul_sub,lxs.tsum_sub ht]; ring
lemma base_pe : M.principalEU base 0 = 1 + k/4 := by
  rw [principal_eq (light_prof base_box zero o0.le),light_eval o0.le,
    show base = payoffOnly s from rfl,prof_high base_box]
  have e : light (s 10) (fun n => s (X n)) = 4 := by
    simp only [light,s10,sX,moment,tsum_mul_right,ltMass]; ring
  rw [e]; simp only [profit,payoffOnly,s3,p,k]; ring
lemma high_tangent {t : ℝ → ℝ} (h : box (payoffOnly t)) :
    4 + 4 * (light (U (t 10)) (fun n => U (t (X n))) - 2*l)
      ≤ light (t 10) (fun n => t (X n)) := by
  have h10 : t 10 ∈ Icc 1 10 := ((ae _).mp h).1.2
  have he (n : ℕ) : t (X n) ∈ Icc 1 (X n) := (((ae _).mp h).2 n).1
  have ht : Summable (fun n => L n * t (X n)) :=
    lxs.of_nonneg_of_le (fun n => mul_nonneg (lp n).le (by linarith [(he n).1]))
      (fun n => mul_le_mul_of_nonneg_left (he n).2 (lp n).le)
  have hu := gross_fin h lp lts
  rw [show gross (payoffOnly t) = (fun z : Point => U (t z.1)) from rfl,
    avg_pay (fun x => U (t x))] at hu
  have htang {w : ℝ} (hw : 1 ≤ w) : 4 + 4*(U w-2*l) ≤ w := by
    rw [← U4]; exact tangent hw (by norm_num)
  have d := ((ls.mul_right (4-8*l)).add (hu.mul_right 4)).tsum_le_tsum (g:=fun n => L n*t (X n))
    (fun n => by
      change L n*(4-8*l)+L n*U (t (X n))*4 ≤ _
      linarith [mul_le_mul_of_nonneg_left (htang (he n).1) (lp n).le]) ht
  rw [((ls.mul_right _).tsum_add (hu.mul_right 4)),tsum_mul_right,tsum_mul_right] at d
  have m := mul_le_mul_of_nonneg_left (htang h10.1) (by linarith [lrange.2] : 0 ≤ 1-ltMass)
  unfold light moment
  unfold ltMass at *
  linarith
lemma slope_ic {t : ℝ → ℝ} {b : ℝ} (h : box (payoffOnly t)) (ho : b ≤ onset)
    (hm : IsArgmax (M.agentEU (payoffOnly t)) M.A b) :
    light (U (t 10)) (fun n => U (t (X n))) - U (t 3) = l + k*b := by
  have hx : IsLocalMax (M.agentEU (payoffOnly t)) b := by
    filter_upwards [op.mem_nhds hm.1] with c hc using hm.2 c hc
  have d := hx.hasDerivAt_eq_zero (agentD h hm.1)
  rw [ED,val,(onsetD ho).1,(onsetD ho).2,(cost_light ho).2,
    show gross (payoffOnly t) = (fun z : Point => U (t z.1)) from rfl,
    avg_pay (fun x => U (t x))] at d
  unfold light; linarith
lemma light_opt {t : ℝ → ℝ} {b : ℝ} (hf : M.IsFeasible (payoffOnly t) b)
    (ho : b ≤ onset) : M.principalEU (payoffOnly t) b ≤ M.principalEU base 0 := by
  obtain ⟨hc,hi,hir,hm⟩ := hf
  have hb := hm.1
  have h := box_of hc
  have e := slope_ic h ho hm
  have low : 1 ≤ t 3 := ((ae _).mp h).1.1.1
  have d := tangent low (show (1:ℝ) ≤ 2 by norm_num)
  rw [U2] at d
  have u := high_tangent h
  rw [agent_eq h hb,light_eval ho,(cost_light ho).1,
    show gross (payoffOnly t) = (fun z : Point => U (t z.1)) from rfl,
    avg_pay (fun x => U (t x))] at hir
  change l+l/2 ≤ (1-p b)*U (t 3)+p b*light (U (t 10)) (fun n => U (t (X n))) - _ at hir
  rw [principal_eq hi,light_eval ho,prof_high h,base_pe]
  change (1-p b)*(3-t 3)+p b*(mean-light (t 10) (fun n => t (X n))) ≤ _
  let Z := light (U (t 10)) (fun n => U (t (X n)))
  change Z - U (t 3) = l+k*b at e
  change _ ≤ _ + p b * Z - _ at hir
  have j : l-k*b/2-k*b^2/2 ≤ U (t 3) := by
    unfold p at hir; nlinarith [congrArg (fun x => b*x) e]
  have r : 2*l+k*b/2-k*b^2/2 ≤ Z := by linarith
  have lo : 2-k*b-k*b^2 ≤ t 3 := by linarith
  have up : 4+2*k*b-2*k*b^2 ≤ light (t 10) (fun n => t (X n)) := by
    change 4+4*(Z-2*l) ≤ _ at u; linarith
  have f := mul_le_mul_of_nonneg_left lo (by linarith [(pb hb).2] : 0 ≤ 1-p b)
  have g := mul_le_mul_of_nonneg_left up (pb hb).1.le
  have i : mean = 5+k/2 := by unfold k; ring
  rw [i]; unfold p at f g ⊢
  linarith [mul_nonneg (mul_nonneg (show 0 ≤ k by linarith [krange.1]) (sq_nonneg b))
    (show 0 ≤ 3/2 - b by linarith [hb.2])]

end HolmstromRefutations.P3
