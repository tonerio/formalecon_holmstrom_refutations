import Dichotomy

/-! A different game: draw a fair coin AFTER effort. Both menu realizations
are legal deterministic binary contracts with the very same two wage schedules.
Compute the agent and principal expectations before the draw. -/

open MeasureTheory Set Papers.Holmstrom1979 Rubinstein.Lecture03 HolmstromRefutations.H79
noncomputable section
namespace HolmstromRefutations.Lottery

def wage (u : ℝ) (x : ℝ) := if x = 2 then u else 0

def first (u v : ℝ) : Rule := dichotomousContract {y 0} (wage u) (wage v)
def second (u v : ℝ) : Rule := dichotomousContract {y 1}ᶜ (wage u) (wage v)

theorem sets : MeasurableSet ({y 0} : Set Signal) ∧ MeasurableSet ({y 1}ᶜ : Set Signal) :=
  ⟨measurableSet_singleton _,(measurableSet_singleton _).compl⟩

theorem first_table (u v : ℝ) : first u v 0 (y 0) = 0 ∧ first u v 2 (y 0) = u ∧
    first u v 2 (y 1) = v ∧ first u v 2 (y 2) = v := by
  norm_num [first,wage,dichotomousContract,y_ne (show (1:ℝ) ≠ 0 by norm_num),
    y_ne (show (2:ℝ) ≠ 0 by norm_num)]

theorem second_table (u v : ℝ) : second u v 0 (y 0) = 0 ∧ second u v 2 (y 0) = u ∧
    second u v 2 (y 1) = v ∧ second u v 2 (y 2) = u := by
  norm_num [second,wage,dichotomousContract,y_ne (show (0:ℝ) ≠ 1 by norm_num),
    y_ne (show (2:ℝ) ≠ 1 by norm_num)]

private theorem menu_ok (σ : Rule) {u v z : ℝ} (hu : u ∈ Icc (49/50:ℝ) (51/50))
    (hv : v ∈ Icc (49/50:ℝ) (51/50)) (hz : z ∈ Icc (49/50:ℝ) (51/50))
    (ht : σ 0 (y 0) = 0 ∧ σ 2 (y 0) = u ∧ σ 2 (y 1) = v ∧ σ 2 (y 2) = z) :
    M.InClass σ ∧ M.principalEU (payoffOnly mid) 0 < M.principalEU σ (1/4) := by
  obtain ⟨a,b,c,d⟩ := ht
  constructor
  · refine ⟨?_,fun _ _ => int_four _⟩
    simp only [M,ae_four,L,I,J,K,a,b,c,d,mem_Icc]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      linarith [hu.1,hu.2,hv.1,hv.2,hz.1,hz.2]
  · have lo : ∀ t ∈ Icc (49/50:ℝ) (51/50), 17/10 ≤ U (2-t) := by
      intro t h
      unfold U
      nlinarith [h.1,h.2]
    rw [zero_pe,principal,a,b,c,d]
    apply lt_of_lt_of_le _ (ev_mono (b:=1/4) (by norm_num [A]) le_rfl
      (lo _ hu) (lo _ hv) (lo _ hz))
    rw [ev_eq]
    norm_num [U,p]

def mixAgent (u v b : ℝ) :=
  (M.agentEU (first u v) b + M.agentEU (second u v) b)/2

theorem mix_identity {u v : ℝ} (hu : U u = 7/4+1/100) (hv : U v = 7/4-1/100) :
    mixAgent u v = M.agentEU (shift u v) := by
  funext b
  obtain ⟨l,i,j,k⟩ := first_table u v
  obtain ⟨l',i',j',k'⟩ := second_table u v
  obtain ⟨l'',i'',j'',k''⟩ := shift_atoms u v
  unfold mixAgent
  rw [agent,agent,agent,l,i,j,k,l',i',j',k',l'',i'',j'',k'',hu,hv]
  have hu1 : U 1 = 7/4 := by norm_num [U]
  rw [hu1]
  unfold ev
  ring

/-- Strict separation of deterministic binary menus and a fair post-effort
lottery. Agent maximizes over the whole open action set, not a finite grid.
Principal improves even conditional on either coin outcome at that action. -/
theorem strict_separation :
    ¬ Dich M mid 0 ∧ ∃ u v : ℝ,
      v < u ∧ M.InClass (first u v) ∧ M.InClass (second u v) ∧
      IsArgmax (mixAgent u v) M.A (1/4) ∧
      mixAgent u v (1/4) - M.agentEU (payoffOnly mid) 0 = 3/573440 ∧
      M.principalEU (payoffOnly mid) 0 < M.principalEU (first u v) (1/4) ∧
      M.principalEU (payoffOnly mid) 0 < M.principalEU (second u v) (1/4) := by
  obtain ⟨u,hu,eu⟩ := pay (by norm_num : (7/4:ℝ)-1/100 ≤ 7/4+1/100) le_rfl
  obtain ⟨v,hv,ev'⟩ := pay le_rfl (by norm_num : (7/4:ℝ)-1/100 ≤ 7/4+1/100)
  obtain ⟨ha,pa⟩ := menu_ok _ hu hv hv (first_table u v)
  obtain ⟨hb,pb⟩ := menu_ok _ hu hv hu (second_table u v)
  refine ⟨no_dich,u,v,?_,ha,hb,?_,?_,pa,pb⟩
  · by_contra! h
    unfold U at eu ev'
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 8-u-v by linarith [hu.2,hv.2])]
  · rw [mix_identity eu ev']; exact shift_arg eu ev'
  · rw [mix_identity eu ev', zero_eu, shift_eu eu ev']; norm_num
end HolmstromRefutations.Lottery
#print axioms HolmstromRefutations.Lottery.strict_separation
#print axioms HolmstromRefutations.Lottery.sets
