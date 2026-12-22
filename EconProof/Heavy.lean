module

public import EconProof.Noise

@[expose] public section

/-! The obstruction to purification is endogenous action choice. A deterministic
contract with integrable principal payoff at even ONE heavy action would let
the agent extract unbounded utility along the sequence of probes. -/
open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.P3
set_option maxHeartbeats 800000

lemma heavy_floor {t : ℝ → ℝ} (h : box (payoffOnly t)) {b : ℝ} (hb : b ∈ A)
    (ho : onset < b)
    (hi : Integrable (fun z : Point => (z.1 - t z.1)*M.f z.1 z.2 b) M.ν) :
    ∀ᶠ n in atTop, X n ≤ 2*t (X n) := by
  have hf := (e_int (prof_pos h) hb).mp hi
  rw [show profit (payoffOnly t) = (fun z : Point => z.1-t z.1) from rfl,
    avg_pay (fun x => x-t x)] at hf
  have hp : 0 < gate onset b := by
    rw [gate,ite_eq_right ho.not_ge]; exact pow_pos (sub_pos.mpr ho) _
  have h0 : 0 < gate onset b * Real.exp B / 2 := half_pos (mul_pos hp (Real.exp_pos _))
  filter_upwards [hf.tendsto_atTop_zero.eventually_lt_const h0] with n hn
  change tail b n * (X n - t (X n)) < gate onset b * Real.exp B / 2 at hn
  have he : t (X n) ∈ Icc 1 (X n) := (((ae _).mp h).2 n).1
  have q : gate onset b * Q n ≤ tail b n := by
    unfold tail; linarith [mul_pos (pb hb).1 (lp n),probe_nn n b]
  have k := lt_of_le_of_lt (mul_le_mul_of_nonneg_right q (sub_nonneg.mpr he.2)) hn
  rw [← qx n] at k
  by_contra! e
  linarith [mul_lt_mul_of_pos_left e (mul_pos hp (qp n))]

lemma heavy_log {t : ℝ → ℝ} (h : box (payoffOnly t)) {b : ℝ} (hb : b ∈ A)
    (ho : onset < b)
    (hi : Integrable (fun z : Point => (z.1 - t z.1)*M.f z.1 z.2 b) M.ν) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ n, B+T n ≤ U (t (X n)) + C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (heavy_floor h hb ho hi)
  refine ⟨B+T N,by unfold B; linarith [Tp N],fun n => ?_⟩
  have hn : 1 ≤ t (X n) := (((ae _).mp h).2 n).1.1
  rcases le_or_gt N n with e|e
  · have ht : 0 < t (X n) := by linarith
    have hx : 0 < X n := Real.exp_pos _
    have j := Real.log_le_sub_one_of_pos (div_pos hx ht)
    rw [Real.log_div hx.ne' ht.ne',show Real.log (X n) = B+T n from Real.log_exp _] at j
    have q := (div_le_iff₀ ht).mpr (hN n e)
    rw [Ulog hn]; unfold B at *; linarith [Tp N]
  · have j : T n ≤ T N := pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e.le) _
    linarith [gross_nonneg hn]

lemma probe_gain (n : ℕ) :
    (2:ℝ)^n/(2*64^3) ≤ tail (testAt n) n * (δ n * T n) := by
  have e : probe n (testAt n) ≤ tail (testAt n) n := by
    unfold tail
    linarith [mul_pos (pb (test_mem n)).1 (lp n),mul_nonneg (gate_nn onset (testAt n)) (qp n).le]
  apply le_trans _ (mul_le_mul_of_nonneg_right e (mul_nonneg (dp n).le (by linarith [Tp n])))
  rw [test_eq,δ,T]
  have j := congrArg (fun r : ℝ => r^5) (ri n)
  apply le_of_eq
  linear_combination -(2:ℝ)^n / (2*64^3) * j

lemma wage_comparison {t : ℝ → ℝ} (h : box (payoffOnly t)) {C : ℝ} (hc : 2 ≤ C)
    (he : ∀ n, B+T n ≤ U (t (X n)) + C) {b : ℝ} (hb : b ∈ A) (i : ℕ) :
    M.agentEU noise b + tail b i * (δ i*T i) ≤ M.agentEU (payoffOnly t) b + C := by
  have ut := tail_finite hb (gross_fin h lp lts) (gross_fin h qp qts)
  have un := tail_finite hb (gross_fin noisy_box lp lts) (gross_fin noisy_box qp qts)
  let D := fun n => tail b n * avg (gross (payoffOnly t)) n +
    tail b n * C - tail b n * avg (gross noise) n
  have hd (n : ℕ) : tail b n * (δ n*T n) ≤ D n := by
    unfold D
    rw [noisy_g,show gross (payoffOnly t) = (fun z : Point => U (t z.1)) from rfl,
      avg_pay (fun x => U (t x))]
    have j : δ n * T n ≤ U (t (X n)) + C - g n := by
      unfold g; linarith [he n, mul_nonneg (dp n).le (show 0 ≤ B by norm_num [B])]
    linarith [mul_le_mul_of_nonneg_left j (tail_pos hb n).le]
  have hs : Summable D := (ut.add ((tsum_tail hb).mul_right C)).sub un
  have hj := (hd i).trans (hs.le_tsum i (fun n _ =>
    (mul_nonneg (tail_pos hb n).le (mul_nonneg (dp n).le (by linarith [Tp n]))).trans (hd n)))
  have eq : (∑' n, D n) = moment (tail b) (avg (gross (payoffOnly t))) +
      (∑' n, tail b n)*C - moment (tail b) (avg (gross noise)) := by
    unfold D moment
    rw [(ut.add ((tsum_tail hb).mul_right C)).tsum_sub un,
      ut.tsum_add ((tsum_tail hb).mul_right C),tsum_mul_right]
  rw [eq] at hj
  have lo : gross noise (3,y false) ≤ gross (payoffOnly t) (3,y false) + C := by
    simp only [gross,payoffOnly,n3,U2]
    have e : 1 ≤ t 3 := ((ae _).mp h).1.1.1
    linarith [gross_nonneg e,l_bounds.2]
  have up : gross noise (10,y false) ≤ gross (payoffOnly t) (10,y false) + C := by
    simp only [gross,payoffOnly,n10,U4]
    have e : 1 ≤ t 10 := ((ae _).mp h).1.2.1
    linarith [gross_nonneg e,l_bounds.2]
  rw [agent_eq noisy_box hb,agent_eq h hb,E,E,val,val]
  have q : (mass b + main b + ∑' n, tail b n)*C = C := by rw [tail_sum hb,one_mul]
  linarith [mul_le_mul_of_nonneg_left lo (mass_pos hb).le,
    mul_le_mul_of_nonneg_left up (main_pos hb).le]

/-- Stronger than failure of IC at the candidate: no best response anywhere. -/
theorem unbounded_agent {t : ℝ → ℝ} (h : box (payoffOnly t)) {b : ℝ} (hb : b ∈ A)
    (ho : onset < b)
    (hi : Integrable (fun z : Point => (z.1 - t z.1)*M.f z.1 z.2 b) M.ν) (R : ℝ) :
    ∃ a ∈ M.A, R < M.agentEU (payoffOnly t) a := by
  obtain ⟨C,hc,he⟩ := heavy_log h hb ho hi
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((R+C-M.Hbar+10+fee)*(2*64^3))
    (by norm_num : (1:ℝ) < 2)
  refine ⟨testAt n,test_mem n,?_⟩
  linarith [wage_comparison h hc he (test_mem n) n,probe_gain n,noisy_floor (test_mem n)]

lemma no_heavy {t : ℝ → ℝ} {b : ℝ} (h : M.InClass (payoffOnly t))
    (hm : IsArgmax (M.agentEU (payoffOnly t)) M.A b) (ho : onset < b) :
    ¬ Integrable (fun z : Point => (z.1-t z.1)*M.f z.1 z.2 b) M.ν := by
  intro hi
  obtain ⟨a,ha,he⟩ := unbounded_agent (box_of h) hm.1 ho hi (M.agentEU (payoffOnly t) b)
  exact he.not_ge (hm.2 a ha)
theorem second : M.IsSecondBest s 0 := by
  refine ⟨⟨class_of_box base_box,light_prof base_box zero o0.le,base_zero.ge,opt⟩,?_⟩
  intro t b hf
  exact light_opt hf (le_of_not_gt fun ho => no_heavy hf.1 hf.2.2.2 ho hf.2.1)

end HolmstromRefutations.P3
