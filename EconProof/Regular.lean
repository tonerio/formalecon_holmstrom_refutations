module

public import EconProof.Law

@[expose] public section

/-! Differentiation is literal: CDFs have the integrated derivative at every
action; the principal's baseline payoff is differentiated only in a light
neighborhood of zero. No derivative of an undefined integral is used. -/
open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.P3
set_option maxHeartbeats 800000

lemma differentiate {F : Point → ℝ} {b : ℝ} (hb : b ∈ A)
    (hf : pos F) (hl : finite L (avg F)) (hq : finite Q (avg F)) :
    HasDerivAt (fun a => ∫ t, F t * M.f t.1 t.2 a ∂M.ν)
      (∫ t, F t * M.fa t.1 t.2 b ∂M.ν) b := by
  rw [ed_eq ((ed_int hf b).mpr (dt_finite hb hl hq))]
  apply (valD hb hl hq).congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hb] with a ha using e_eq ((e_int hf ha).mpr (tail_finite ha hl hq))

def event (x : ℝ) (z : Point) : ℝ := if z.1 ≤ x then 1 else 0
lemma ev_pos (x : ℝ) : pos (event x) := by
  intro n; simp only [event]; split <;> norm_num
lemma ev_avg (x : ℝ) : avg (event x) = fun n => if X n ≤ x then 1 else 0 :=
  avg_pay (fun z => if z ≤ x then 1 else 0)
lemma ev_bd (x : ℝ) (n : ℕ) : avg (event x) n ∈ Icc (0:ℝ) 1 := by
  simp only [ev_avg]; split <;> norm_num
lemma ev_fin (x : ℝ) {v : ℕ → ℝ} (hv : Summable v) (hp : ∀ n, 0 < v n) :
    finite v (avg (event x)) :=
  hv.of_nonneg_of_le (fun n => mul_nonneg (hp n).le (ev_bd x n).1)
    (fun n => mul_le_of_le_one_right (hp n).le (ev_bd x n).2)
lemma cdf_eq (x : ℝ) (d : Point → ℝ) :
    ∫ t in Prod.fst ⁻¹' Iic x, d t ∂nu = ∫ t, event x t * d t ∂nu := by
  rw [← integral_indicator (measurable_fst measurableSet_Iic)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [Set.indicator,event,ite_mul]
lemma cdfD {b : ℝ} (hb : b ∈ A) (x : ℝ) :
    HasDerivAt (fun a => M.payoffDist x a)
      (∫ t in Prod.fst ⁻¹' Iic x, M.fa t.1 t.2 b ∂M.ν) b := by
  have d := differentiate hb (ev_pos x) (ev_fin x ls lp) (ev_fin x qs qp)
  change HasDerivAt _ (∫ t in Prod.fst ⁻¹' Iic x, M.fa t.1 t.2 b ∂nu) b
  rw [cdf_eq]
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun a => cdf_eq x (fun t => M.f t.1 t.2 a))
lemma cdf_ED {b : ℝ} (hb : b ∈ A) (x : ℝ) :
    HasDerivWithinAt (fun a => M.payoffDist x a) (ED (event x) b) M.A b := by
  have d := cdfD hb x
  have i := (ed_int (ev_pos x) b).mpr (dt_finite hb (ev_fin x ls lp) (ev_fin x qs qp))
  have e := (cdf_eq x (fun t => M.fa t.1 t.2 b)).trans (ed_eq i)
  rw [← show (∫ t in Prod.fst ⁻¹' Iic x, M.fa t.1 t.2 b ∂M.ν) = ED (event x) b from e]
  exact d.hasDerivWithinAt
lemma cdf_low (b : ℝ) {x : ℝ} (hx : x ≤ 3) :
    ED (event x) b = dm b * (if 3 ≤ x then 1 else 0) := by
  have e : avg (event x) = fun _ => 0 := by
    rw [ev_avg]; funext n; exact ite_eq_right (by linarith [Xlarge n])
  rw [ED,val,e]; simp [moment,event,show ¬ (10:ℝ) ≤ x by linarith]
lemma fosd : M.FaNonpos := by
  intro b hb x
  refine ⟨_,cdf_ED hb x,?_⟩
  rcases le_or_gt x 3 with h|h
  · rw [cdf_low b h]; split <;> simp [(dm_neg b).le]
  have h1 := (dt_finite hb (ev_fin x ls lp) (ev_fin x qs qp)).tsum_le_tsum
    (g:=fun n => dt b n * oneSeq n)
    (fun n => mul_le_mul_of_nonneg_left (ev_bd x n).2 (dt_pos b n).le)
    (dt_finite hb (finite_one ls) (finite_one qs))
  have h2 : (1-ltMass)*event x (10,y false) ≤ 1-ltMass := by
    unfold event; split <;> linarith [lrange.2]
  have h3 : event x (3,y false) = 1 := ite_eq_left h.le
  rw [ED,val,h3,mul_one]
  change moment (dt b) (avg (event x)) ≤ moment (dt b) oneSeq at h1
  linarith [sum_dm hb]
lemma strict_cdf : M.FaNegSomewhere := by
  intro b hb
  refine ⟨3,_,cdf_ED hb 3,?_⟩
  rw [cdf_low b le_rfl,ite_eq_left le_rfl,mul_one]; exact dm_neg b

def s (x : ℝ) : ℝ := if x = 3 then 2 else 4
def gross (σ : Rule) (t : Point) := U (σ t.1 t.2)
def profit (σ : Rule) (t : Point) := t.1 - σ t.1 t.2
def base := (payoffOnly s : Rule)
def box (σ : Rule) := ∀ᵐ z ∂nu, σ z.1 z.2 ∈ Icc 1 z.1
lemma box_eq (σ : Rule) :
    (∀ᵐ z ∂M.ν, σ z.1 z.2 ∈ Icc M.c (M.d+z.1)) ↔ box σ := by simp [M,box]
lemma box_of {σ : Rule} (hi : M.InClass σ) : box σ := (box_eq σ).mp hi.1
lemma gross_nonneg {w : ℝ} (h : 1 ≤ w) : 0 ≤ U w := by rw [Ulog h]; exact Real.log_nonneg h
lemma gross_bound {σ : Rule} (h : box σ) (n : ℕ) :
    0 ≤ gross σ (X n,y false) ∧ 0 ≤ gross σ (X n,y true) ∧
      gross σ (X n,y false) ≤ B+T n ∧ gross σ (X n,y true) ≤ B+T n := by
  have e := ((ae _).mp h).2 n
  have up {w : ℝ} (hw : w ∈ Icc 1 (X n)) : U w ≤ B+T n := by
    rw [Ulog hw.1,← Real.log_exp (B+T n)]
    exact Real.log_le_log (by linarith [hw.1]) hw.2
  exact ⟨gross_nonneg e.1.1,gross_nonneg e.2.1,up e.1,up e.2⟩
lemma gross_pos {σ : Rule} (h : box σ) : pos (gross σ) :=
  fun n => ⟨(gross_bound h n).1,(gross_bound h n).2.1⟩
lemma avg_est {F : Point → ℝ} (n : ℕ) {u : ℝ}
    (h : F (X n,y false) ≤ u) (j : F (X n,y true) ≤ u) : avg F n ≤ u := by
  unfold avg
  nlinarith [mul_le_mul_of_nonneg_left h (dp n).le,
    mul_le_mul_of_nonneg_left j (by linarith [du n] : 0 ≤ 1-δ n)]
lemma avg_nn {F : Point → ℝ} (h : pos F) (n : ℕ) : 0 ≤ avg F n :=
  add_nonneg (mul_nonneg (dp n).le (h n).1)
    (mul_nonneg (by linarith [du n]) (h n).2)
lemma gross_fin {σ : Rule} (h : box σ) {v : ℕ → ℝ} (hp : ∀ n, 0 < v n)
    (hs : Summable (fun n => v n * (B+T n))) : finite v (avg (gross σ)) :=
  hs.of_nonneg_of_le (fun n => mul_nonneg (hp n).le (avg_nn (gross_pos h) n))
    (fun n => mul_le_mul_of_nonneg_left
      (avg_est n (gross_bound h n).2.2.1 (gross_bound h n).2.2.2) (hp n).le)
lemma class_of_box {σ : Rule} (h : box σ) : M.InClass σ :=
  ⟨(box_eq σ).mpr h,fun _ hb => (e_int (gross_pos h) hb).mpr
    (tail_finite hb (gross_fin h lp lts) (gross_fin h qp qts))⟩
lemma prof_pos {σ : Rule} (h : box σ) : pos (profit σ) := by
  intro n
  have e := ((ae _).mp h).2 n
  exact ⟨sub_nonneg.mpr e.1.2,sub_nonneg.mpr e.2.2⟩
lemma prof_fin {σ : Rule} (h : box σ) : finite L (avg (profit σ)) := by
  refine lxs.of_nonneg_of_le (fun n => mul_nonneg (lp n).le (avg_nn (prof_pos h) n)) ?_
  intro n
  have e := ((ae _).mp h).2 n
  apply mul_le_mul_of_nonneg_left _ (lp n).le
  apply avg_est <;> simp only [profit] <;> linarith [e.1.1,e.2.1]
lemma light_finite {v : ℕ → ℝ} (h : finite L v) {b : ℝ} (hb : b ≤ onset) :
    finite (tail b) v := by
  rw [light_tail hb]; unfold finite; simp_rw [mul_assoc]; exact h.mul_left _
lemma light_eval {b : ℝ} (hb : b ≤ onset) (F : Point → ℝ) :
    E F b = (1-p b)*F (3,y false) + p b * light (F (10,y false)) (avg F) := by
  rw [E,val,light_tail hb,light_mass hb,main,light]
  unfold moment; simp_rw [mul_assoc,tsum_mul_left]; ring
lemma light_prof {σ : Rule} (h : box σ) {b : ℝ} (hb : b ∈ A) (h0 : b ≤ onset) :
    Integrable (fun t => M.G (t.1-σ t.1 t.2)*M.f t.1 t.2 b) M.ν :=
  (e_int (prof_pos h) hb).mpr (light_finite (prof_fin h) h0)
lemma agent_eq {σ : Rule} (h : box σ) {b : ℝ} (hb : b ∈ A) :
    M.agentEU σ b = E (gross σ) b - cost b := by
  have i : Integrable (fun t => gross σ t * M.f t.1 t.2 b) M.ν := (class_of_box h).2 _ hb
  change (∫ t, (gross σ t-cost b)*M.f t.1 t.2 b ∂M.ν) = _
  simp_rw [sub_mul]
  rw [integral_sub i ((density b hb).1.const_mul _),integral_const_mul,(density b hb).2,
    mul_one,e_eq i]
lemma agentD {σ : Rule} (h : box σ) {b : ℝ} (hb : b ∈ A) :
    HasDerivAt (M.agentEU σ) (ED (gross σ) b - dc b) b := by
  apply ((valD hb (gross_fin h lp lts) (gross_fin h qp qts)).sub (costD hb)).congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hb] with a ha using agent_eq h ha
lemma principal_eq {σ : Rule} {b : ℝ}
    (h : Integrable (fun t => M.G (t.1-σ t.1 t.2)*M.f t.1 t.2 b) M.ν) :
    M.principalEU σ b = E (profit σ) b := e_eq (F:=profit σ) h

lemma sX (n : ℕ) : s (X n) = 4 := ite_eq_right (by linarith [Xlarge n])
lemma band : M.StrictlyInsideBand s := by
  simp only [SignalModel.StrictlyInsideBand,M,ae,sX,zero_add]
  norm_num [s]
  intro n; linarith [Xlarge n]
lemma base_box : box base := by
  apply (box_eq _).mp
  exact band.mono fun _ h => ⟨h.1.le,h.2.le⟩
lemma o0 : (0:ℝ) < onset := by norm_num [onset]
lemma reg : M.DiffUnderIntegralAt s 0 := by
  have hg := gross_fin base_box lp lts
  have hq := gross_fin base_box qp qts
  have hu := (ed_int (gross_pos base_box) 0).mpr (dt_finite zero hg hq)
  have hp := (ed_int (prof_pos base_box) 0).mpr
    (by rw [(onsetD o0.le).2]; exact prof_fin base_box)
  refine ⟨(deriv_density zero).1,hu,hp, fun x => (cdfD zero x).hasDerivWithinAt,?_,
    (differentiate zero (gross_pos base_box) hg hq).hasDerivWithinAt,?_⟩
  · rw [(deriv_density zero).2]
    exact (hasDerivAt_const 0 (1:ℝ)).hasDerivWithinAt.congr
      (fun b hb => (density b hb).2) (density 0 zero).2
  · let F := profit base
    let z := light (F (10,y false)) (avg F)
    have h : HasDerivAt (fun b => (1-p b)*F (3,y false) + p b*z)
        (ED F 0) 0 := by
      rw [ED,val,(onsetD o0.le).1,(onsetD o0.le).2]
      convert! (((pd 0).const_sub 1).mul_const (F (3,y false))).add ((pd 0).mul_const z) using 1
      unfold z light; ring
    have e := ed_eq (F:=F) hp
    change HasDerivWithinAt (M.principalEU base) (∫ t, F t * M.fa t.1 t.2 0 ∂M.ν) M.A 0
    rw [e]; apply HasDerivAt.hasDerivWithinAt
    apply h.congr_of_eventuallyEq
    filter_upwards [op.mem_nhds zero,gt_mem_nhds o0] with b hb hbo
    exact (principal_eq (light_prof base_box hb hbo.le)).trans (light_eval hbo.le _)
end HolmstromRefutations.P3
