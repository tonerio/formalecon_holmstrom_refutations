/-
Definitions adapted from Formal Economics, commit
0747db1a64949b3b1d744fa76eb46898fca7d518, Apache-2.0.
Modified: extracted the vocabulary of five claims, combined modules,
and ported to Lean 4.36.0. See the enclosing repository for full sources.
-/

module

public import EconProof.Definitions
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section


namespace Rubinstein.Lecture04
open Rubinstein.Lecture01 Rubinstein.Lecture02
theorem aux_strict_iff_gt {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ)
    (hrep : Represents w u) (a b : ↥(nonnegOrthant K)) :
    w.Strict a b ↔ u a > u b := by
  unfold WeakPreference.Strict
  rw [hrep a b, hrep b a]
  constructor
  · rintro ⟨_, h2⟩; exact not_le.mp h2
  · intro h; exact ⟨h.le, not_le.mpr h⟩
theorem aux_isFeasibleDirection_of_mem_improvementDirSet {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ)
    (hd : d ∈ improvementDirSet w x) : IsFeasibleDirection x d := by
  obtain ⟨lamStar, hlamStar, hforall⟩ := hd
  refine ⟨lamStar, hlamStar, ?_⟩
  intro lam hlam0 hlamlt
  obtain ⟨hmem, _⟩ := hforall lam hlam0 hlamlt
  exact hmem

end Rubinstein.Lecture04

open MeasureTheory Set Filter Topology
namespace Papers.Holmstrom1979
lemma aux_gen_tangent_le {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ univ φ) (hd : Differentiable ℝ φ)
    (x y : ℝ) : φ y ≤ φ x + deriv φ x * (y - x) := by
  rcases lt_trichotomy x y with h | rfl | h
  · have h1 := hφ.slope_le_of_hasDerivAt (mem_univ x) (mem_univ y) h (hd x).hasDerivAt
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith
  · simp
  · have h1 := hφ.le_slope_of_hasDerivAt (mem_univ y) (mem_univ x) h (hd x).hasDerivAt
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    nlinarith

namespace GeneralSignalModel
variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)
lemma aux_r1_concaveOn (hconc : M.AgentRiskAverse) {b : ℝ} (hb : b ∈ M.A) :
    ConcaveOn ℝ univ (fun w => M.H w b) := by
  obtain ⟨h1, h2, h3⟩ := hconc b hb
  exact concaveOn_univ_of_deriv2_nonpos h1 h2 fun x => by
    simpa [Function.iterate_succ] using (h3 x).le

end GeneralSignalModel
end Papers.Holmstrom1979
