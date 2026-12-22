module

public import EconProof.Tail

@[expose] public section

/-! Each probe transfers mass out of the low state, never back. At every
interior action its entire infinite series is locally a finite sum. -/
open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.P3
set_option maxHeartbeats 800000

def cut (n : ℕ) := 1/8 - r n/32
def probe (n : ℕ) (b : ℝ) := r n * gate (cut n) b
def probeD (n : ℕ) (b : ℝ) := r n * dg (cut n) b
def probeDD (n : ℕ) (b : ℝ) := r n * ddg (cut n) b
def testAt (n : ℕ) := 1/8 - r n/64
def onset : ℝ := 1/64
def brake : ℝ := 1/16
def oneSeq (_ : ℕ) : ℝ := 1
def scan (v : ℕ → ℝ) (b : ℝ) := ∑' n, probe n b * v n
def scanD (v : ℕ → ℝ) (b : ℝ) := ∑' n, probeD n b * v n
def scanDD (v : ℕ → ℝ) (b : ℝ) := ∑' n, probeDD n b * v n

lemma cut_min (n : ℕ) : 3/32 ≤ cut n := by unfold cut; linarith [ru n]
lemma test_mem (n : ℕ) : testAt n ∈ A := by
  unfold testAt; constructor <;> linarith [rp n,ru n]
lemma test_eq (n : ℕ) : probe n (testAt n) = r n ^ 4 / 64^3 := by
  have h : cut n < testAt n := by unfold testAt cut; linarith [rp n]
  rw [probe,gate,ite_eq_right h.not_ge]; unfold cut testAt; ring
lemma probe_nn (n : ℕ) (b : ℝ) : 0 ≤ probe n b := mul_nonneg (rp n).le (gate_nn _ _)
lemma probeD_nn (n : ℕ) (b : ℝ) : 0 ≤ probeD n b := mul_nonneg (rp n).le (dg_nn _ _)
lemma scan_nn {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) (b : ℝ) : 0 ≤ scan v b :=
  tsum_nonneg fun n => mul_nonneg (probe_nn n b) (hv n)
lemma scanD_nn {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) (b : ℝ) : 0 ≤ scanD v b :=
  tsum_nonneg fun n => mul_nonneg (probeD_nn n b) (hv n)
lemma scan_zero (v : ℕ → ℝ) {b : ℝ} (hb : b ≤ 3/32) : scan v b = 0 := by
  unfold scan; simp [probe,gate,show ∀ n, b ≤ cut n from fun n => hb.trans (cut_min n)]
lemma scanD_zero (v : ℕ → ℝ) {b : ℝ} (hb : b ≤ 3/32) : scanD v b = 0 := by
  unfold scanD; simp [probeD,dg,show ∀ n, b ≤ cut n from fun n => hb.trans (cut_min n)]

lemma local_finite {b : ℝ} (hb : b ∈ A) :
    ∃ S : Finset ℕ, ∀ᶠ a in 𝓝 b, ∀ n ∉ S, a ≤ cut n := by
  have h : Tendsto cut atTop (𝓝 (1/8)) := by
    have t : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)
    unfold cut; simpa only [zero_div,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ)/8)).sub (t.div_const 32)
  obtain ⟨c,hbc,hc⟩ := exists_between hb.2
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually_const_lt hc)
  refine ⟨Finset.range N,?_⟩
  filter_upwards [gt_mem_nhds hbc] with a ha n hn
  exact (ha.trans (hN n (not_lt.mp (mt Finset.mem_range.mpr hn)))).le

lemma probe_s (v : ℕ → ℝ) {b : ℝ} (hb : b ∈ A) :
    Summable (fun n => probe n b * v n) := by
  obtain ⟨S,hS⟩ := local_finite hb
  exact summable_of_ne_finset_zero (s:=S) fun n hn => by
    simp [probe,gate,hS.self_of_nhds n hn]
lemma probeD_s (v : ℕ → ℝ) {b : ℝ} (hb : b ∈ A) :
    Summable (fun n => probeD n b * v n) := by
  obtain ⟨S,hS⟩ := local_finite hb
  exact summable_of_ne_finset_zero (s:=S) fun n hn => by
    simp [probeD,dg,hS.self_of_nhds n hn]
lemma scan_deriv (v : ℕ → ℝ) {b : ℝ} (hb : b ∈ A) :
    HasDerivAt (scan v) (scanD v b) b := by
  obtain ⟨S,hS⟩ := local_finite hb
  unfold scanD
  rw [tsum_eq_sum (s:=S) (fun n hn => by simp [probeD,dg,hS.self_of_nhds n hn])]
  apply (HasDerivAt.fun_sum (u:=S) (A:=fun n a => probe n a * v n)
    (A':=fun n => probeD n b * v n)
    (fun n _ => ((gd (cut n) b).const_mul (r n)).mul_const (v n))).congr_of_eventuallyEq
  filter_upwards [hS] with a ha
  exact tsum_eq_sum fun n hn => by simp [probe,gate,ha n hn]
lemma scan_second (v : ℕ → ℝ) {b : ℝ} (hb : b ∈ A) :
    HasDerivAt (scanD v) (scanDD v b) b := by
  obtain ⟨S,hS⟩ := local_finite hb
  unfold scanDD
  rw [tsum_eq_sum (s:=S) (fun n hn => by simp [probeDD,ddg,hS.self_of_nhds n hn])]
  apply (HasDerivAt.fun_sum (u:=S) (A:=fun n a => probeD n a * v n)
    (A':=fun n => probeDD n b * v n)
    (fun n _ => ((gdd (cut n) b).const_mul (r n)).mul_const (v n))).congr_of_eventuallyEq
  filter_upwards [hS] with a ha
  exact tsum_eq_sum fun n hn => by simp [probeD,dg,ha n hn]
lemma scan_small {b : ℝ} (hb : b ∈ A) : scan oneSeq b ≤ 1/256 := by
  have h := (probe_s oneSeq hb).tsum_le_tsum (g:=fun n => r n * (1/512))
    (fun n => by
      rw [oneSeq,mul_one]; exact mul_le_mul_of_nonneg_left
        (small_gate (by linarith [cut_min n]) hb) (rp n).le) (rs.mul_right _)
  rw [tsum_mul_right,rt] at h
  unfold scan; linarith

def mass (b : ℝ) := 1-p b - gate onset b * qt - scan oneSeq b
def main (b : ℝ) := p b * (1-ltMass)
def tail (b : ℝ) (n : ℕ) := p b * L n + gate onset b * Q n + probe n b
def dm (b : ℝ) := -1 - dg onset b * qt - scanD oneSeq b
def dt (b : ℝ) (n : ℕ) := L n + dg onset b * Q n + probeD n b

lemma mass_pos {b : ℝ} (hb : b ∈ A) : 0 < mass b := by
  have h := mul_le_mul (small_gate (show 0 ≤ onset by norm_num [onset]) hb)
    qrange.2 qrange.1 (by norm_num)
  unfold mass; linarith [(pb hb).2,scan_small hb]
lemma main_pos {b : ℝ} (hb : b ∈ A) : 0 < main b :=
  mul_pos (pb hb).1 (by linarith [lrange.2])
lemma tail_pos {b : ℝ} (hb : b ∈ A) (n : ℕ) : 0 < tail b n :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (pb hb).1 (lp n))
    (mul_nonneg (gate_nn _ _) (qp n).le)) (probe_nn _ _)
lemma dt_pos (b : ℝ) (n : ℕ) : 0 < dt b n :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (lp n)
    (mul_nonneg (dg_nn _ _) (qp n).le)) (probeD_nn _ _)
lemma dm_neg (b : ℝ) : dm b < 0 := by
  unfold dm; linarith [mul_nonneg (dg_nn onset b) qrange.1,scanD_nn (v:=oneSeq) (fun _ => zero_le_one) b]
lemma massD {b : ℝ} (hb : b ∈ A) : HasDerivAt mass (dm b) b :=
  (((pd b).const_sub 1).sub ((gd onset b).mul_const qt)).sub (scan_deriv oneSeq hb)
lemma dmD {b : ℝ} (hb : b ∈ A) : DifferentiableAt ℝ dm b :=
  (((hasDerivAt_const b (-1:ℝ)).sub ((gdd onset b).mul_const qt)).sub
    (scan_second oneSeq hb)).differentiableAt
lemma mainD (b : ℝ) : HasDerivAt main (1-ltMass) b := by
  have d := (pd b).mul_const (1-ltMass)
  rw [one_mul] at d; exact d
lemma tailD (n : ℕ) (b : ℝ) : HasDerivAt (fun a => tail a n) (dt b n) b := by
  have d := (((pd b).mul_const (L n)).add ((gd onset b).mul_const (Q n))).add
      ((gd (cut n) b).const_mul (r n))
  rw [one_mul] at d; exact d
lemma dtD (n : ℕ) (b : ℝ) : DifferentiableAt ℝ (fun a => dt a n) b :=
  ((((gdd onset b).mul_const (Q n)).const_add (L n)).add
    ((gdd (cut n) b).const_mul (r n))).differentiableAt

def moment (w v : ℕ → ℝ) := ∑' n, w n * v n
def finite (w v : ℕ → ℝ) := Summable (fun n => w n * v n)
def light (z : ℝ) (v : ℕ → ℝ) := (1-ltMass)*z + moment L v
lemma tail_finite {b : ℝ} (hb : b ∈ A) {v : ℕ → ℝ} (hl : finite L v) (hq : finite Q v) :
    finite (tail b) v := by
  unfold finite tail
  simp_rw [add_mul,mul_assoc]
  exact ((hl.mul_left (p b)).add (hq.mul_left (gate onset b))).add (probe_s v hb)
lemma tail_moment {b : ℝ} (hb : b ∈ A) {v : ℕ → ℝ} (hl : finite L v) (hq : finite Q v) :
    moment (tail b) v = p b * moment L v + gate onset b * moment Q v + scan v b := by
  unfold moment tail
  simp_rw [add_mul,mul_assoc]
  rw [((hl.mul_left _).add (hq.mul_left _)).tsum_add (probe_s v hb),
    (hl.mul_left _).tsum_add (hq.mul_left _),tsum_mul_left,tsum_mul_left]
  rfl
lemma dt_finite {b : ℝ} (hb : b ∈ A) {v : ℕ → ℝ} (hl : finite L v) (hq : finite Q v) :
    finite (dt b) v := by
  unfold finite dt
  simp_rw [add_mul,mul_assoc]
  exact (hl.add (hq.mul_left (dg onset b))).add (probeD_s v hb)
lemma dt_moment {b : ℝ} (hb : b ∈ A) {v : ℕ → ℝ} (hl : finite L v) (hq : finite Q v) :
    moment (dt b) v = moment L v + dg onset b * moment Q v + scanD v b := by
  unfold moment dt
  simp_rw [add_mul,mul_assoc]
  rw [(hl.add (hq.mul_left _)).tsum_add (probeD_s v hb),
    hl.tsum_add (hq.mul_left _),tsum_mul_left]
  rfl
lemma light_tail {b : ℝ} (hb : b ≤ onset) : tail b = fun n => p b * L n := by
  have e : ∀ n, b ≤ cut n := fun n => hb.trans (by unfold onset; linarith [cut_min n])
  funext n; simp [tail,probe,gate,hb,e]
lemma light_mass {b : ℝ} (hb : b ≤ onset) : mass b = 1-p b := by
  simp [mass,gate,hb,scan_zero oneSeq (hb.trans (by norm_num [onset]))]
lemma onsetD {b : ℝ} (hb : b ≤ onset) : dm b = -1 ∧ dt b = L := by
  have e : ∀ n, b ≤ cut n := fun n => hb.trans (by unfold onset; linarith [cut_min n])
  constructor
  · simp [dm,dg,hb,scanD_zero oneSeq (hb.trans (by norm_num [onset]))]
  · funext n; simp [dt,dg,hb,probeD,e]
lemma excess_nn (n : ℕ) : 0 ≤ excess n := by linarith [(g_bound n).1]
lemma le_fin : finite L excess :=
  lts.of_nonneg_of_le (fun n => mul_nonneg (lp n).le (excess_nn n))
    (fun n => mul_le_mul_of_nonneg_left (g_bound n).2 (lp n).le)
lemma qe_fin : finite Q excess :=
  qts.of_nonneg_of_le (fun n => mul_nonneg (qp n).le (excess_nn n))
    (fun n => mul_le_mul_of_nonneg_left (g_bound n).2 (qp n).le)
def launch := moment Q excess
def bias := moment L excess
lemma launch_large : 100000000 ≤ launch := by
  have e : 1/3 ≤ Q 0 := by
    norm_num [Q,T,Real.exp_neg]
    exact (one_div_le_one_div_of_le (by positivity) Real.exp_one_lt_three.le) |>.trans
      (by simp [one_div])
  exact le_trans (by nlinarith [e,(g_bound 0).1] : (100000000:ℝ) ≤ Q 0 * excess 0)
    (qe_fin.le_tsum 0 (fun n _ => mul_nonneg (qp n).le (excess_nn n)))
lemma bias_range : 0 ≤ bias ∧ bias ≤ 1 := by
  refine ⟨tsum_nonneg (fun n => mul_nonneg (lp n).le (excess_nn n)),?_⟩
  have h := le_fin.tsum_le_tsum (g:=fun n => L n * X n)
    (fun n => mul_le_mul_of_nonneg_left ((g_bound n).2.trans
      (by unfold X; linarith [Real.add_one_le_exp (B+T n)])) (lp n).le) lxs
  simp_rw [lx] at h; rw [tsum_div_const] at h
  exact h.trans (by linarith [show (∑' n, Q n) ≤ 2 from qrange.2])

def fee := (launch + 100)*1000000000
def extra (b : ℝ) := gate onset b * qt + scan oneSeq b
def cost (b : ℝ) := l*b + k*b^2/2 + extra b*l + scan excess b + fee * gate brake b
def dc (b : ℝ) := l + k*b + (dg onset b * qt + scanD oneSeq b)*l +
    scanD excess b + fee * dg brake b

lemma fee_pos : 0 < fee := by unfold fee; linarith [launch_large]
lemma costD {b : ℝ} (hb : b ∈ A) : HasDerivAt cost (dc b) b := by
  have d : HasDerivAt (fun x => l*x+k*x^2/2) (l+k*b) b := by
    convert! ((hasDerivAt_id' b).const_mul l).add
      ((((hasDerivAt_id' b).pow 2).const_mul k).div_const 2) using 1
    norm_num; ring
  exact ((d.add ((((gd onset b).mul_const qt).add (scan_deriv oneSeq hb)).mul_const l)).add
    (scan_deriv excess hb)).add ((gd brake b).const_mul fee)
lemma dc_pos {b : ℝ} (hb : b ∈ A) : 0 < dc b := by
  have h := mul_nonneg (add_nonneg (mul_nonneg (dg_nn onset b) qrange.1)
    (scanD_nn (v:=oneSeq) (fun _ => zero_le_one) b)) (by linarith [l_bounds.1] : 0 ≤ l)
  unfold dc; nlinarith [h,scanD_nn excess_nn b,mul_nonneg fee_pos.le (dg_nn brake b),
    l_bounds.1,krange.1,krange.2,hb.1]
lemma cost_light {b : ℝ} (hb : b ≤ onset) : cost b = l*b + k*b^2/2 ∧ dc b = l + k*b := by
  have h : b ≤ 3/32 := hb.trans (by norm_num [onset])
  have h' : b ≤ brake := hb.trans (by norm_num [onset,brake])
  simp [cost,dc,extra,gate,dg,hb,h',scan_zero _ h,scanD_zero _ h]

end HolmstromRefutations.P3
