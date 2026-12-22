module

public import EconProof.Light

@[expose] public section

/-! A rent-reducing lottery. With probability δₙ the tail wage is one
instead of the entire output. The principal's conditional expected residual
is summable under the heavy component, but the log discount can grow. -/
open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.P3
set_option maxHeartbeats 800000

def noise (x : ℝ) (i : Y) := if x = 3 then (2:ℝ) else if x = 10 then 4
  else if i.2 then x else 1
lemma n3 : noise 3 (y false) = 2 := by norm_num [noise]
lemma n10 : noise 10 (y false) = 4 := by norm_num [noise]
lemma nX (n : ℕ) : noise (X n) (y false) = 1 ∧ noise (X n) (y true) = X n := by
  simp [noise,y,show X n ≠ 3 by linarith [Xlarge n],show X n ≠ 10 by linarith [Xlarge n]]
lemma noisy_box : box noise := by
  rw [box,ae]
  refine ⟨?_,fun n => ?_⟩
  · norm_num [n3,n10]
  · simp only [(nX n).1,(nX n).2,mem_Icc]; refine ⟨⟨le_rfl,?_⟩,⟨?_,le_rfl⟩⟩ <;>
      linarith [Xlarge n]
lemma noisy_g : avg (gross noise) = g := by
  funext n
  simp only [avg,gross,(nX n).1,(nX n).2,Ulog le_rfl,Real.log_one,
    Ulog (show 1 ≤ X n by linarith [Xlarge n]),g]
  rw [X,Real.log_exp]; ring
lemma noisy_pr (n : ℕ) : avg (profit noise) n = δ n * (X n-1) := by
  simp [avg,profit,(nX n).1,(nX n).2]
lemma noisy_q : finite Q (avg (profit noise)) := by
  refine (rs.mul_right (Real.exp B)).of_nonneg_of_le
    (fun n => mul_nonneg (qp n).le (avg_nn (prof_pos noisy_box) n)) ?_
  intro n
  rw [noisy_pr,← qx n]
  have h : δ n ≤ r n := by unfold δ; linarith [rp n]
  calc Q n * (δ n * (X n-1))
      ≤ Q n * (r n * X n) := mul_le_mul_of_nonneg_left
        (mul_le_mul h (by linarith) (by linarith [Xlarge n]) (rp n).le) (qp n).le
    _ = _ := by ring
lemma noisy_int {b : ℝ} (hb : b ∈ A) :
    Integrable (fun z => M.G (z.1-noise z.1 z.2)*M.f z.1 z.2 b) M.ν :=
  (e_int (prof_pos noisy_box) hb).mpr (tail_finite hb (prof_fin noisy_box) noisy_q)

def gain (b : ℝ) := p b*bias - k*b^2/2 + gate onset b*launch - fee*gate brake b
lemma noisy_eu {b : ℝ} (hb : b ∈ A) : M.agentEU noise b = M.Hbar + gain b := by
  have v : avg (gross noise) = fun n => 2*l + excess n := by
    rw [noisy_g]; funext n; unfold excess; ring
  rw [gross_split hb noisy_box (by simp [gross,n3,U2]) (by simp [gross,n10,U4]) v
      (tail_finite hb le_fin qe_fin),tail_moment hb le_fin qe_fin]
  unfold gain bias launch; ring
lemma noisy_floor {b : ℝ} (hb : b ∈ A) :
    M.Hbar - 10 - fee ≤ M.agentEU noise b := by
  rw [noisy_eu hb,gain]
  have h : b^2 ≤ 1 := by nlinarith [hb.1,hb.2]
  have e := mul_le_mul_of_nonneg_left
    ((small_gate (by norm_num [brake] : 0 ≤ brake) hb).trans (by norm_num : (1:ℝ)/512 ≤ 1))
    fee_pos.le
  nlinarith [e,krange.1,krange.2,mul_nonneg (pb hb).1.le bias_range.1,
    mul_nonneg (gate_nn onset b) (by linarith [launch_large] : 0 ≤ launch)]

lemma gain_cont : Continuous gain := by
  have h (a : ℝ) : Continuous (gate a) := continuous_iff_continuousAt.2 fun b =>
    (gd a b).continuousAt
  exact (((continuous_const.add continuous_id).mul continuous_const |>.sub
    ((continuous_const.mul (continuous_id.pow 2)).div_const _)).add
    ((h onset).mul continuous_const)).sub (continuous_const.mul (h brake))
lemma peak : 2 < gain brake := by
  have hb : brake ∈ A := by norm_num [brake,A]
  have h := mul_nonneg (pb hb).1.le bias_range.1
  rw [gain,gate,ite_eq_right (by norm_num [brake,onset] : ¬ brake ≤ onset),gate,ite_eq_left le_rfl]
  unfold brake onset at *; linarith [launch_large,krange.2]
lemma gain_low {b : ℝ} (hb : b ∈ A) (ho : b ≤ onset) : gain b ≤ 1 := by
  rw [gain,gate,ite_eq_left ho]
  nlinarith [mul_nonneg (by linarith [krange.1] : 0 ≤ k) (sq_nonneg b),
    mul_nonneg fee_pos.le (gate_nn brake b),bias_range.2,(pb hb).1,(pb hb).2]
lemma gain_high {b : ℝ} (hb : b ∈ A) (ho : 3/32 ≤ b) : gain b ≤ 1 := by
  have h : (1:ℝ)/32768 ≤ gate brake b := by
    unfold brake gate; rw [ite_eq_right (by linarith)]
    exact le_trans (by norm_num : (1:ℝ)/32768 ≤ (1/32:ℝ)^3)
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have j := mul_le_mul_of_nonneg_left h fee_pos.le
  have e := mul_le_mul_of_nonneg_right (small_gate o0.le hb)
    (by linarith [launch_large] : 0 ≤ launch)
  unfold gain fee at *
  nlinarith [launch_large,mul_nonneg (by linarith [krange.1] : 0 ≤ k) (sq_nonneg b),
    bias_range.2,(pb hb).1,(pb hb).2]
lemma noisy_opt : ∃ b, IsArgmax (M.agentEU noise) M.A b ∧ onset < b ∧
    M.agentEU base 0 < M.agentEU noise b := by
  have hi : brake ∈ Icc onset (3/32) := by norm_num [brake,onset]
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨brake,hi⟩ gain_cont.continuousOn
  have ha : b ∈ A := by
    constructor <;> linarith [o0,hb.1,hb.2]
  have ht := peak.trans_le (hmax hi)
  have ho : onset < b := lt_of_not_ge fun h => by linarith [gain_low ha h]
  refine ⟨b,⟨ha,fun c hc => ?_⟩,ho,?_⟩
  · rw [noisy_eu ha,noisy_eu hc]
    apply add_le_add_right
    rcases le_or_gt c onset with h|h
    · linarith [gain_low hc h]
    rcases le_or_gt (3/32) c with j|j
    · linarith [gain_high hc j]
    exact hmax (show c ∈ Icc onset (3/32) from ⟨h.le,j.le⟩)
  · rw [noisy_eu ha,base_zero]; linarith

lemma noisy_tail_lb (n : ℕ) : 6 ≤ avg (profit noise) n := by
  rw [noisy_pr,δ]
  have h : (2:ℝ)^n ≤ T n := le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)
  have j : 12 * (2:ℝ)^n ≤ X n - 1 := by
    have e := Real.quadratic_le_exp_of_nonneg (show 0 ≤ B + T n by unfold B; linarith [Tp n])
    unfold X B at *; nlinarith [Tp n]
  nlinarith [mul_le_mul_of_nonneg_left j (rp n).le,ri n]
lemma noisy_better {b : ℝ} (hb : b ∈ A) (ho : onset < b) :
    M.principalEU base 0 < M.principalEU noise b := by
  have ht := ((tsum_tail hb).mul_right 6).tsum_le_tsum
    (g:=fun n => tail b n * avg (profit noise) n)
    (fun n => mul_le_mul_of_nonneg_left (noisy_tail_lb n) (tail_pos hb n).le)
    (tail_finite hb (prof_fin noisy_box) noisy_q)
  rw [tsum_mul_right] at ht
  have m : mass b ≤ 1-p b := by
    unfold mass
    linarith [mul_nonneg (gate_nn onset b) qrange.1,scan_nn (v:=oneSeq) (fun _ => zero_le_one) b]
  have j : k ≤ 10 + 1/100 := by
    rw [k,mean_eq]; linarith [lrange.1,qrange.2]
  rw [base_pe,principal_eq (noisy_int hb),E,val,moment]
  simp only [profit,n3,n10] at *
  unfold onset at ho; unfold p at m
  linarith [tail_sum hb]
theorem valuable : ∃ b, M.StrictlyParetoDominates noise b s 0 := by
  obtain ⟨b,hm,ho,h⟩ := noisy_opt
  exact ⟨b,class_of_box noisy_box,noisy_int hm.1,hm,noisy_better hm.1 ho,h⟩

end HolmstromRefutations.P3
