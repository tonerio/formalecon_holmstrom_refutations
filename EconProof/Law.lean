module

public import EconProof.Probes

@[expose] public section

/-! The reference measure carries the fixed conditional lottery. In particular
the density, and not just its score, is independent of both signal coordinates. -/
open MeasureTheory Set Filter Topology Papers.Holmstrom1979 Rubinstein.Lecture03
noncomputable section
namespace HolmstromRefutations.P3
set_option maxHeartbeats 800000

abbrev Y := Unit × Bool
abbrev Point := ℝ × Y
abbrev Rule := ℝ → Y → ℝ
def y (i : Bool) : Y := ((),i)
def coin (n : ℕ) : Measure Point :=
  ENNReal.ofReal (δ n) • Measure.dirac (X n,y false) +
  ENNReal.ofReal (1-δ n) • Measure.dirac (X n,y true)
def nu : Measure Point := Measure.dirac (3,y false) + Measure.dirac (10,y false) + Measure.sum coin
def tab (a z : ℝ) (v : ℕ → ℝ) (x : ℝ) := if x = 3 then a else if x = 10 then z
  else v (Function.invFun X x)
@[simp] lemma t3 (a z : ℝ) (v : ℕ → ℝ) : tab a z v 3 = a := by simp [tab]
@[simp] lemma t10 (a z : ℝ) (v : ℕ → ℝ) : tab a z v 10 = z := by norm_num [tab]
@[simp] lemma tX (a z : ℝ) (v : ℕ → ℝ) (n : ℕ) : tab a z v (X n) = v n := by
  simp [tab,show X n ≠ 3 by linarith [Xlarge n],show X n ≠ 10 by linarith [Xlarge n],
    Function.leftInverse_invFun Xinj n]
def dens (x b : ℝ) := tab (mass b) (main b) (tail b) x
def ddens (x b : ℝ) := tab (dm b) (1-ltMass) (dt b) x
def M : SignalModel Y where
  A := A
  ν := nu
  U := U
  V := cost
  G := id
  f := fun x _ => dens x
  fa := fun x _ => ddens x
  faa := fun x _ => deriv (ddens x)
  c := 1
  d := 0
  Hbar := l + l/2

lemma ae (P : Point → Prop) : (∀ᵐ z ∂nu, P z) ↔
    (P (3,y false) ∧ P (10,y false)) ∧ ∀ n, P (X n,y false) ∧ P (X n,y true) := by
  have h (n : ℕ) : ENNReal.ofReal (δ n) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (dp n)
  have j (n : ℕ) : ENNReal.ofReal (1-δ n) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by linarith [du n])
  simp only [nu,coin,ae_add_measure_iff,Measure.ae_sum_iff,Measure.ae_ennreal_smul_measure_iff (h _),
    Measure.ae_ennreal_smul_measure_iff (j _),ae_dirac_eq,Filter.eventually_pure]
lemma coin_int (F : Point → ℝ) (n : ℕ) : Integrable F (coin n) :=
  integrable_add_measure.mpr ⟨(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top,
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top⟩
def avg (F : Point → ℝ) (n : ℕ) :=
  δ n * F (X n,y false) + (1-δ n) * F (X n,y true)
lemma coin_avg (F : Point → ℝ) (n : ℕ) : ∫ z, F z ∂coin n = avg F n := by
  obtain ⟨h,j⟩ := integrable_add_measure.mp (coin_int F n)
  rw [coin,integral_add_measure h j,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (dp n).le,ENNReal.toReal_ofReal (by linarith [du n] : 0 ≤ 1-δ n),
    integral_dirac,integral_dirac]
  rfl
lemma sum_int (F : Point → ℝ) :
    Integrable F nu ↔ Summable (avg (fun z => |F z|)) := by
  rw [nu,integrable_add_measure,integrable_sum_measure_iff]
  simp_rw [Real.norm_eq_abs,coin_avg]
  exact ⟨fun h => h.2.2, fun h => ⟨integrable_add_measure.mpr
    ⟨integrable_dirac (by simp),integrable_dirac (by simp)⟩,coin_int F,h⟩⟩
lemma eval {F : Point → ℝ} (h : Integrable F nu) :
    ∫ z, F z ∂nu = F (3,y false) + F (10,y false) + ∑' n, avg F n := by
  obtain ⟨h1,h2⟩ := integrable_add_measure.mp h
  obtain ⟨h3,h4⟩ := integrable_add_measure.mp h1
  rw [nu,integral_add_measure h1 h2,integral_add_measure h3 h4,integral_dirac,
    integral_dirac,integral_sum_measure h2]
  simp_rw [coin_avg]

def val (a z : ℝ) (v : ℕ → ℝ) (F : Point → ℝ) :=
  a * F (3,y false) + z * F (10,y false) + moment v (avg F)
def pos (F : Point → ℝ) := ∀ n, 0 ≤ F (X n,y false) ∧ 0 ≤ F (X n,y true)
lemma avg_mul (a z : ℝ) (v : ℕ → ℝ) (F : Point → ℝ) :
    avg (fun t => F t * tab a z v t.1) = fun n => v n * avg F n := by
  funext n; simp only [avg,tX]; ring
lemma int_iff (a z : ℝ) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    {F : Point → ℝ} (hf : pos F) :
    Integrable (fun t => F t * tab a z v t.1) nu ↔ finite v (avg F) := by
  rw [sum_int]
  have e : avg (fun t => |F t * tab a z v t.1|) = fun n => v n * avg F n := by
    funext n
    simp only [avg,tX,abs_of_nonneg (mul_nonneg (hf n).1 (hv n).le),
      abs_of_nonneg (mul_nonneg (hf n).2 (hv n).le)]
    ring
  rw [e]; rfl
lemma integrate (a z : ℝ) (v : ℕ → ℝ) {F : Point → ℝ}
    (hi : Integrable (fun t => F t * tab a z v t.1) nu) :
    ∫ t, F t * tab a z v t.1 ∂nu = val a z v F := by
  rw [eval hi,avg_mul]; simp only [val,t3,t10,moment]; ring
def E (F : Point → ℝ) (b : ℝ) := val (mass b) (main b) (tail b) F
def ED (F : Point → ℝ) (b : ℝ) := val (dm b) (1-ltMass) (dt b) F
lemma e_int {F : Point → ℝ} (hf : pos F) {b : ℝ} (hb : b ∈ A) :
    Integrable (fun t => F t * M.f t.1 t.2 b) M.ν ↔ finite (tail b) (avg F) :=
  int_iff _ _ (tail_pos hb) hf
lemma e_eq {F : Point → ℝ} {b : ℝ} (h : Integrable (fun t => F t * M.f t.1 t.2 b) M.ν) :
    ∫ t, F t * M.f t.1 t.2 b ∂M.ν = E F b := integrate _ _ _ h
lemma ed_int {F : Point → ℝ} (hf : pos F) (b : ℝ) :
    Integrable (fun t => F t * M.fa t.1 t.2 b) M.ν ↔ finite (dt b) (avg F) :=
  int_iff _ _ (dt_pos b) hf
lemma ed_eq {F : Point → ℝ} {b : ℝ} (h : Integrable (fun t => F t * M.fa t.1 t.2 b) M.ν) :
    ∫ t, F t * M.fa t.1 t.2 b ∂M.ν = ED F b := integrate _ _ _ h

lemma val_eq {F : Point → ℝ} {b : ℝ} (hb : b ∈ A)
    (hl : finite L (avg F)) (hq : finite Q (avg F)) :
    E F b = mass b * F (3,y false) + p b * light (F (10,y false)) (avg F)
      + gate onset b * moment Q (avg F) + scan (avg F) b := by
  rw [E,val,tail_moment hb hl hq,main,light]; ring
lemma valD {F : Point → ℝ} {b : ℝ} (hb : b ∈ A)
    (hl : finite L (avg F)) (hq : finite Q (avg F)) :
    HasDerivAt (E F) (ED F b) b := by
  unfold ED val
  rw [dt_moment hb hl hq]
  have d := ((((massD hb).mul_const (F (3,y false))).add
    ((pd b).mul_const (light (F (10,y false)) (avg F)))).add
    ((gd onset b).mul_const (moment Q (avg F)))).add (scan_deriv (avg F) hb)
  have e : dm b * F (3,y false) + (1-ltMass)*F (10,y false) +
      (moment L (avg F) + dg onset b * moment Q (avg F) + scanD (avg F) b) =
      dm b * F (3,y false) + 1*light (F (10,y false)) (avg F)
      + dg onset b * moment Q (avg F) + scanD (avg F) b := by unfold light; ring
  rw [e]; apply d.congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hb] with a ha using val_eq ha hl hq

lemma avg_pay (v : ℝ → ℝ) : avg (fun t => v t.1) = fun n => v (X n) := by
  funext n; unfold avg; ring
lemma finite_one {v : ℕ → ℝ} (hv : Summable v) : finite v oneSeq := by
  simpa [finite,oneSeq] using hv
lemma sum_mass {b : ℝ} (hb : b ∈ A) :
    mass b + main b + moment (tail b) oneSeq = 1 := by
  rw [tail_moment hb (finite_one ls) (finite_one qs),mass,main]
  have h (v : ℕ → ℝ) : moment v oneSeq = ∑' n, v n := by simp [moment,oneSeq]
  rw [h,h]; unfold ltMass qt; ring
lemma sum_dm {b : ℝ} (hb : b ∈ A) :
    dm b + (1-ltMass) + moment (dt b) oneSeq = 0 := by
  rw [dt_moment hb (finite_one ls) (finite_one qs),dm]
  have h (v : ℕ → ℝ) : moment v oneSeq = ∑' n, v n := by simp [moment,oneSeq]
  rw [h,h]; unfold ltMass qt; ring
lemma density (b : ℝ) (hb : b ∈ M.A) :
    Integrable (fun z => M.f z.1 z.2 b) M.ν ∧ ∫ z, M.f z.1 z.2 b ∂M.ν = 1 := by
  have hf : pos (fun _ => 1) := fun _ => ⟨zero_le_one,zero_le_one⟩
  have he : avg (fun _ => 1) = oneSeq := avg_pay (fun _ => 1)
  have h := (e_int hf hb).mpr (by rw [he]; exact tail_finite hb (finite_one ls) (finite_one qs))
  have i := e_eq h
  rw [E,val,he,mul_one,mul_one,sum_mass hb] at i
  simpa only [one_mul] using And.intro h i
lemma deriv_density {b : ℝ} (hb : b ∈ A) :
    Integrable (fun z => M.fa z.1 z.2 b) M.ν ∧ ∫ z, M.fa z.1 z.2 b ∂M.ν = 0 := by
  have hf : pos (fun _ => 1) := fun _ => ⟨zero_le_one,zero_le_one⟩
  have he : avg (fun _ => 1) = oneSeq := avg_pay (fun _ => 1)
  have h := (ed_int hf b).mpr (by rw [he]; exact dt_finite hb (finite_one ls) (finite_one qs))
  have i := ed_eq h
  rw [ED,val,he,mul_one,mul_one,sum_dm hb] at i
  simpa only [one_mul] using And.intro h i
lemma zeroFree : M.ZeroFreeAlongActions := by
  simp only [SignalModel.ZeroFreeAlongActions,M,ae,dens,t3,t10,tX]
  exact ⟨⟨fun _ hb => mass_pos hb,fun _ hb => main_pos hb⟩,
    fun n => ⟨fun _ hb => tail_pos hb n,fun _ hb => tail_pos hb n⟩⟩
lemma acc {b : ℝ} (hb : b ∈ A) : AccPt b (𝓟 A) := by
  have sub : 𝓝[≠] b ≤ 𝓟 A :=
    le_principal_iff.mpr (mem_nhdsWithin_of_mem_nhds (op.mem_nhds hb))
  unfold AccPt; rw [inf_eq_left.mpr sub]; infer_instance
lemma denD {b : ℝ} (hb : b ∈ A) (x : ℝ) :
    HasDerivAt (dens x) (ddens x b) b ∧ DifferentiableAt ℝ (ddens x) b := by
  change HasDerivAt (fun a => dens x a) (ddens x b) b ∧
      DifferentiableAt ℝ (fun a => ddens x a) b
  by_cases e : x = 3
  · simp only [e,dens,ddens,t3]; exact ⟨massD hb,dmD hb⟩
  by_cases f : x = 10
  · simp only [f,dens,ddens,t10]; exact ⟨mainD b,differentiableAt_const _⟩
  simp only [dens,ddens,tab,ite_eq_right e,ite_eq_right f]
  exact ⟨tailD _ b,dtD _ b⟩
lemma standing : M.Standing := by
  refine ⟨risk,?_,density,fun b hb => zeroFree.mono (fun _ h => h b hb),?_⟩
  · change Differentiable ℝ (id : ℝ → ℝ) ∧ Differentiable ℝ (deriv (id : ℝ → ℝ)) ∧
      ∀ w, deriv (deriv (id : ℝ → ℝ)) w ≤ 0
    simp
  · intro b hb
    exact ⟨acc hb, fun x _ => ⟨(denD hb x).1.hasDerivWithinAt,
      (denD hb x).2.hasDerivAt.hasDerivWithinAt⟩⟩
lemma marginal : M.MarginalDisutilityPos := by
  intro b hb
  refine ⟨(costD hb).differentiableAt.differentiableWithinAt,?_⟩
  exact ((costD hb).hasDerivWithinAt.derivWithin (op.uniqueDiffWithinAt hb)).symm ▸ dc_pos hb
lemma noninfo : IsNoninformative M.A M.ν M.f :=
  ⟨fun _ _ => 1,dens,fun _ _ => Eventually.of_forall fun _ => (one_mul _).symm⟩
lemma footnote : M.InFootnote21Class :=
  .inl fun b _ => ⟨fun x => ddens x b / dens x b,Eventually.of_forall fun _ => rfl⟩

end HolmstromRefutations.P3
