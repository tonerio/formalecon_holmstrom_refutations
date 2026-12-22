import Wedge

/-!
An ordinal auditor may choose any real direction based on the entire
transcript so far. Even with no uniform depth bound, its accepting run
on the priceable apex also accepts some genuinely nonpriceable apex.
Only improvement-direction membership at the apex is observable.
-/
open Rubinstein.Lecture01 Rubinstein.Lecture02 Rubinstein.Lecture04 HolmstromRefutations.L04

noncomputable section
namespace HolmstromRefutations.Wedge

abbrev Dir := Fin 2 → ℝ
abbrev Audit := List Bool → Sum Bool Dir

def test (θ : ℝ) (d : Dir) : Bool := decide (0 < score θ (d 0) (d 1))

theorem test_eq (θ : ℝ) (d : Dir) :
    test θ d = true ↔ d ∈ improvementDirSet (pref θ) apex := by
  rw [ray]
  exact decide_eq_true_iff

theorem right_stable (d : Dir) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → test t d = test 0 d := by
  let x := 2*(d 0 + d 1)
  let r := rad (d 0) (d 1)
  have h : 0 ≤ r := rad_nn _ _
  by_cases hx : 0 < x
  · have hp : 0 < r+1 := by linarith
    refine ⟨x/(r+1),div_pos hx hp,?_⟩
    intro t ht hδ
    have h₁ : 0 < x - t*r := by linarith [(lt_div_iff₀ hp).mp hδ]
    change decide (0 < x-t*r) = decide (0 < x-0*r)
    simp [h₁,hx]
  · refine ⟨1,zero_lt_one,?_⟩
    intro t ht _
    have h₁ : ¬0 < x - t*r := by linarith [mul_nonneg ht.le h]
    change decide (0 < x-t*r) = decide (0 < x-0*r)
    simp [h₁,hx]

/-- No totality assumption and no fixed universe of probe directions. -/
inductive Run (σ : Audit) (θ : ℝ) (b : Bool) : List Bool → Prop where
  | stop {s} : σ s = .inl b → Run σ θ b s
  | ask {s d} : σ s = .inr d → Run σ θ b (test θ d :: s) → Run σ θ b s

theorem same_run {σ : Audit} {b : Bool} {s : List Bool} (h : Run σ 0 b s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → Run σ t b s := by
  induction h with
  | stop e => exact ⟨1,zero_lt_one,fun _ _ _ => .stop e⟩
  | @ask s d e _ ih =>
    obtain ⟨δ,hδ,hd⟩ := right_stable d
    obtain ⟨ε,hε,he⟩ := ih
    refine ⟨min δ ε,lt_min hδ hε,?_⟩
    intro t ht hsmall
    obtain ⟨a,c⟩ := lt_min_iff.mp hsmall
    apply Run.ask e
    rw [hd t ht a]
    exact he t ht c

theorem no_adaptive_certificate (σ : Audit) (accept : Run σ 0 true []) :
    (pref 0).IsDifferentiable ∧ ∀ ε : ℝ, 0 < ε → ∃ θ : ℝ, 0 < θ ∧ θ < ε ∧
      Represents (pref θ) (util θ) ∧ IsDifferentiableUtility (util θ) ∧
      IsStronglyIncreasingOnOrthant (util θ) ∧ IsQuasiconcaveOnOrthant (util θ) ∧
      Run σ θ true [] ∧ ¬(pref θ).IsDifferentiableAt apex := by
  refine ⟨differentiable_zero,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := same_run accept
  let θ := min 2 (min ε δ)/2
  have hpos := lt_min (by norm_num : (0:ℝ) < 2) (lt_min hε hδ)
  have hp : 0 < θ := half_pos hpos
  obtain ⟨ht,h⟩ := lt_min_iff.mp (half_lt_self hpos)
  obtain ⟨a,c⟩ := lt_min_iff.mp h
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := wedge_iff hp.le ht
  exact ⟨θ,hp,a,h₁,h₂,h₃,h₄,hd _ hp c,no_price hp ht⟩

end HolmstromRefutations.Wedge
#print axioms HolmstromRefutations.Wedge.no_adaptive_certificate
