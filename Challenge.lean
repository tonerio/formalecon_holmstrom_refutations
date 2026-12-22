/-
Definitions adapted from Formal Economics, commit
0747db1a64949b3b1d744fa76eb46898fca7d518, Apache-2.0.
Modified: extracted the vocabulary of five claims, combined modules,
and ported to Lean 4.36.0. See the enclosing repository for full sources.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ClusterPt

@[expose] public section

namespace Rubinstein.Lecture01
structure WeakPreference (X : Type*) where
  rel : X → X → Prop
  refl : ∀ x : X, rel x x
  complete : ∀ x y : X, x ≠ y → rel x y ∨ rel y x
  trans : ∀ x y z : X, rel x y → rel y z → rel x z
variable {X : Type*}
def WeakPreference.Strict (w : WeakPreference X) (x y : X) : Prop := w.rel x y ∧ ¬ w.rel y x
end Rubinstein.Lecture01
namespace Rubinstein.Lecture02
open Rubinstein.Lecture01
variable {X : Type*}
def Represents (w : WeakPreference X) (U : X → ℝ) : Prop := ∀ x y : X, w.rel x y ↔ U x ≥ U y
end Rubinstein.Lecture02
namespace Rubinstein.Lecture03
variable {X : Type*}
def IsArgmax (f : X → ℝ) (A : Set X) (a : X) : Prop := a ∈ A ∧ ∀ x ∈ A, f x ≤ f a
end Rubinstein.Lecture03
namespace Rubinstein.Lecture04
open Rubinstein.Lecture01 Rubinstein.Lecture02
variable {K : ℕ}
def nonnegOrthant (K : ℕ) : Set (Fin K → ℝ) := { x | ∀ k, 0 ≤ x k }
def linearValue (v : Fin K → ℝ) (x : ↥(nonnegOrthant K)) : ℝ := ∑ k, v k * x.val k
def convexCombination {K : ℕ} (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x y : ↥(nonnegOrthant K)) : ↥(nonnegOrthant K) :=
  ⟨fun k => α * x.val k + (1 - α) * y.val k, by
    intro k
    exact add_nonneg (mul_nonneg hα0 (x.property k))
      (mul_nonneg (sub_nonneg.mpr hα1) (y.property k))⟩
def IsQuasiconcaveOnOrthant {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ) : Prop := ∀ (y a b : ↥(nonnegOrthant K)) (α :
    ℝ) (hα0 : 0 < α) (hα1 : α < 1), u a ≥ u y → u b ≥ u y → u (convexCombination α hα0.le hα1.le a b) ≥ u y
def IsFeasibleDirection (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ) : Prop := ∃ lamStar : ℝ, 0 < lamStar ∧ ∀ lam : ℝ,
    0 < lam → lam < lamStar → x.val + lam • d ∈ nonnegOrthant K
def valueEvalSet (v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K)) (x : ↥(nonnegOrthant K)) : Set (Fin K → ℝ) :=
    { d | IsFeasibleDirection x d ∧ 0 < linearValue d (v x) }
def _root_.Rubinstein.Lecture01.WeakPreference.IsImprovement {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K)) (x :
    ↥(nonnegOrthant K)) (z : Fin K → ℝ) : Prop := ∃ h : x.val + z ∈ nonnegOrthant K, w.Strict ⟨x.val + z, h⟩ x
def _root_.Rubinstein.Lecture01.WeakPreference.IsImprovementDirection {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ) : Prop := ∃ lamStar : ℝ, 0 < lamStar ∧ ∀ lam : ℝ, 0 < lam →
    lam < lamStar → w.IsImprovement x (lam • d)
def improvementDirSet (w : WeakPreference ↥(nonnegOrthant K)) (x : ↥(nonnegOrthant K)) : Set (Fin K → ℝ) :=
    { d | w.IsImprovementDirection x d }
def _root_.Rubinstein.Lecture01.WeakPreference.IsDifferentiableAt {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (x : ↥(nonnegOrthant K)) : Prop := ∃ v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K), improvementDirSet w x =
    valueEvalSet v x
def _root_.Rubinstein.Lecture01.WeakPreference.IsDifferentiable {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K)) :
    Prop := ∀ x : ↥(nonnegOrthant K), w.IsDifferentiableAt x
def HasGradientField {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ) (g : ↥(nonnegOrthant K) → (Fin K → ℝ)) : Prop := ∀ (x :
    ↥(nonnegOrthant K)) (d : Fin K → ℝ) (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < δ → ∀ (h :
    x.val + ε • d ∈ nonnegOrthant K), |(u ⟨x.val + ε • d, h⟩ - u x) / ε - ∑ k, d k * g x k| < η
def IsDifferentiableUtility {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ) : Prop := ∃ g : ↥(nonnegOrthant K) → (Fin K → ℝ),
    HasGradientField u g
def IsStronglyIncreasingOnOrthant {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ) : Prop := ∀ x y : ↥(nonnegOrthant K), (∀ k,
    x.val k ≥ y.val k) → x ≠ y → u x > u y
end Rubinstein.Lecture04
open MeasureTheory Set Filter Topology
namespace Papers.Holmstrom1979
structure SignalModel (Y : Type*) [MeasurableSpace Y] where
  A : Set ℝ
  ν : Measure (ℝ × Y)
  U : ℝ → ℝ
  V : ℝ → ℝ
  G : ℝ → ℝ
  f : ℝ → Y → ℝ → ℝ
  fa : ℝ → Y → ℝ → ℝ
  faa : ℝ → Y → ℝ → ℝ
  c : ℝ
  d : ℝ
  Hbar : ℝ
def payoffOnly {Y : Type*} (s : ℝ → ℝ) : ℝ → Y → ℝ := fun x _ => s x
namespace SignalModel
variable {Y : Type*} [MeasurableSpace Y] (M : SignalModel Y)
structure Standing : Prop where
  agent_riskAverse : Differentiable ℝ M.U ∧ Differentiable ℝ (deriv M.U) ∧
    ∀ w, deriv (deriv M.U) w < 0
  principal_concave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
    ∀ w, deriv (deriv M.G) w ≤ 0
  density : ∀ b ∈ M.A, Integrable (fun p => M.f p.1 p.2 b) M.ν ∧ ∫ p, M.f p.1 p.2 b ∂M.ν = 1
  support : ∀ b ∈ M.A, ∀ᵐ p ∂M.ν, 0 < M.f p.1 p.2 b
  derivs_wellDefined : ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ ∀ x y,
    HasDerivWithinAt (fun b' => M.f x y b') (M.fa x y b) M.A b ∧
    HasDerivWithinAt (fun b' => M.fa x y b') (M.faa x y b) M.A b
def InClass (σ : ℝ → Y → ℝ) : Prop := (∀ᵐ p ∂M.ν, σ p.1 p.2 ∈ Icc M.c (M.d + p.1)) ∧ ∀ b ∈ M.A, Integrable (fun p =>
    M.U (σ p.1 p.2) * M.f p.1 p.2 b) M.ν
noncomputable def principalEU (σ : ℝ → Y → ℝ) (b : ℝ) : ℝ := ∫ p, M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 b ∂M.ν
noncomputable def agentEU (σ : ℝ → Y → ℝ) (b : ℝ) : ℝ := ∫ p, (M.U (σ p.1 p.2) - M.V b) * M.f p.1 p.2 b ∂M.ν
def IsFeasible (σ : ℝ → Y → ℝ) (a : ℝ) : Prop := M.InClass σ ∧ Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1
    p.2 a) M.ν ∧ M.Hbar ≤ M.agentEU σ a ∧ Rubinstein.Lecture03.IsArgmax (M.agentEU σ) M.A a
def IsSecondBest (s : ℝ → ℝ) (a : ℝ) : Prop := M.IsFeasible (payoffOnly s) a ∧ ∀ (s' : ℝ → ℝ) (a' : ℝ),
    M.IsFeasible (payoffOnly s') a' → M.principalEU (payoffOnly s') a' ≤ M.principalEU (payoffOnly s) a
def StrictlyParetoDominates (σ : ℝ → Y → ℝ) (a' : ℝ) (s : ℝ → ℝ) (a : ℝ) : Prop := M.InClass σ ∧ Integrable
    (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') M.ν ∧ Rubinstein.Lecture03.IsArgmax (M.agentEU σ) M.A a' ∧
    M.principalEU (payoffOnly s) a < M.principalEU σ a' ∧ M.agentEU (payoffOnly s) a < M.agentEU σ a'
noncomputable def payoffDist (t b : ℝ) : ℝ := ∫ p in Prod.fst ⁻¹' Iic t, M.f p.1 p.2 b ∂M.ν
def MarginalDisutilityPos : Prop := ∀ b ∈ M.A, DifferentiableWithinAt ℝ M.V M.A b ∧ 0 < derivWithin M.V M.A b
def FaNonpos : Prop := ∀ b ∈ M.A, ∀ t, ∃ D, HasDerivWithinAt (fun b' => M.payoffDist t b') D M.A b ∧ D ≤ 0
def FaNegSomewhere : Prop := ∀ b ∈ M.A, ∃ t, ∃ D, HasDerivWithinAt (fun b' => M.payoffDist t b') D M.A b ∧ D < 0
def Eq16At (a : ℝ) : Prop := ∃ hbar : ℝ → ℝ, ∀ᵐ p ∂M.ν, M.fa p.1 p.2 a / M.f p.1 p.2 a = hbar p.1
def InFootnote21Class : Prop := (∀ a ∈ M.A, M.Eq16At a) ∨ ∀ a ∈ M.A, ¬ M.Eq16At a
def StrictlyInsideBand (s : ℝ → ℝ) : Prop := ∀ᵐ p ∂M.ν, M.c < s p.1 ∧ s p.1 < M.d + p.1
def PrincipalMarginalUtilityPos : Prop := ∀ᵐ p ∂M.ν, ∀ t ∈ Icc M.c (M.d + p.1), 0 < deriv M.G (p.1 - t)
def AgentMarginalUtilityNonneg : Prop := ∀ᵐ p ∂M.ν, ∀ t ∈ Icc M.c (M.d + p.1), 0 ≤ deriv M.U t
def AgentChoiceWellSeparated (s : ℝ → ℝ) (a : ℝ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ b ∈ M.A, ε ≤ |b - a| →
    M.agentEU (payoffOnly s) b + δ ≤ M.agentEU (payoffOnly s) a
def AgentChoiceQuadraticGrowth (s : ℝ → ℝ) (a : ℝ) : Prop := ∃ k > 0, ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
    M.agentEU (payoffOnly s) b + k * (b - a) ^ 2 ≤ M.agentEU (payoffOnly s) a
def AgentChoiceQuadraticLowerBound (s : ℝ → ℝ) (a : ℝ) : Prop := ∃ K > 0, ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
    M.agentEU (payoffOnly s) a - K * (b - a) ^ 2 ≤ M.agentEU (payoffOnly s) b
def DiffUnderIntegralAt (s : ℝ → ℝ) (a : ℝ) : Prop := Integrable (fun p => M.fa p.1 p.2 a) M.ν ∧ Integrable
    (fun p => M.U (s p.1) * M.fa p.1 p.2 a) M.ν ∧ Integrable (fun p => M.G (p.1 - s p.1) * M.fa p.1 p.2 a) M.ν ∧
    (∀ t, HasDerivWithinAt (fun b => M.payoffDist t b) (∫ p in Prod.fst ⁻¹' Iic t, M.fa p.1 p.2 a ∂M.ν) M.A a) ∧
    HasDerivWithinAt (fun b => ∫ p, M.f p.1 p.2 b ∂M.ν) (∫ p, M.fa p.1 p.2 a ∂M.ν) M.A a ∧ HasDerivWithinAt (fun b =>
    ∫ p, M.U (s p.1) * M.f p.1 p.2 b ∂M.ν) (∫ p, M.U (s p.1) * M.fa p.1 p.2 a ∂M.ν) M.A a ∧ HasDerivWithinAt (fun b =>
    M.principalEU (payoffOnly s) b) (∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) M.A a
def ZeroFreeAlongActions : Prop := ∀ᵐ p ∂M.ν, ∀ b ∈ M.A, 0 < M.f p.1 p.2 b
def FinitelyCarried : Prop := ∃ S : Finset (ℝ × Y), (∀ p ∈ S, MeasurableSet ({p} : Set (ℝ × Y))) ∧ M.ν (↑S)ᶜ = 0
end SignalModel
end Papers.Holmstrom1979
open MeasureTheory
namespace Papers.Holmstrom1979
variable {Y : Type*} [MeasurableSpace Y]
def IsNoninformative (A : Set ℝ) (ν : Measure (ℝ × Y)) (f : ℝ → Y → ℝ → ℝ) : Prop := ∃ (g : ℝ → Y → ℝ) (h : ℝ → ℝ →
    ℝ), ∀ a ∈ A, ∀ᵐ p ∂ν, f p.1 p.2 a = g p.1 p.2 * h p.1 a
def IsInformative (A : Set ℝ) (ν : Measure (ℝ × Y)) (f : ℝ → Y → ℝ → ℝ) : Prop := ¬ IsNoninformative A ν f
section AdditionalSignal
variable {Y₁ Y₂ : Type*} [MeasurableSpace (Y₁ × Y₂)]
def IsNoninformativeGiven (A : Set ℝ) (ν : Measure (ℝ × (Y₁ × Y₂))) (f : ℝ → Y₁ × Y₂ → ℝ → ℝ) : Prop := ∃ (h : ℝ →
    Y₁ → ℝ → ℝ) (g : ℝ → Y₁ → Y₂ → ℝ), ∀ a ∈ A, ∀ᵐ p ∂ν, f p.1 p.2 a = h p.1 p.2.1 a * g p.1 p.2.1 p.2.2
def IsInformativeGiven (A : Set ℝ) (ν : Measure (ℝ × (Y₁ × Y₂))) (f : ℝ → Y₁ × Y₂ → ℝ → ℝ) : Prop :=
    ¬ IsNoninformativeGiven A ν f
end AdditionalSignal
end Papers.Holmstrom1979
open MeasureTheory Set
namespace Papers.Holmstrom1979
def payoffAndFirst {Y₁ Y₂ : Type*} (s : ℝ → Y₁ → ℝ) : ℝ → Y₁ × Y₂ → ℝ := fun x y => s x y.1
namespace SignalModel
variable {Y₁ Y₂ : Type*} [MeasurableSpace (Y₁ × Y₂)] (M : SignalModel (Y₁ × Y₂))
def IsSecondBestGiven (s : ℝ → Y₁ → ℝ) (a : ℝ) : Prop := M.IsFeasible (payoffAndFirst s) a ∧ ∀ (s' : ℝ → Y₁ →
    ℝ) (a' : ℝ), M.IsFeasible (payoffAndFirst s') a' → M.principalEU (payoffAndFirst s') a' ≤ M.principalEU
    (payoffAndFirst s) a
def StrictlyParetoDominatesGiven (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ) (s : ℝ → Y₁ → ℝ) (a : ℝ) : Prop := M.InClass σ ∧
    Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') M.ν ∧ Rubinstein.Lecture03.IsArgmax (M.agentEU σ) M.A
    a' ∧ M.principalEU (payoffAndFirst s) a < M.principalEU σ a' ∧ M.agentEU (payoffAndFirst s) a < M.agentEU σ a'
def StrictlyInsideBandGiven (s : ℝ → Y₁ → ℝ) : Prop := ∀ᵐ p ∂M.ν, M.c < s p.1 p.2.1 ∧ s p.1 p.2.1 < M.d + p.1
def AgentChoiceWellSeparatedGiven (s : ℝ → Y₁ → ℝ) (a : ℝ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ b ∈ M.A, ε ≤ |b - a| →
    M.agentEU (payoffAndFirst s) b + δ ≤ M.agentEU (payoffAndFirst s) a
def AgentChoiceQuadraticGrowthGiven (s : ℝ → Y₁ → ℝ) (a : ℝ) : Prop := ∃ k > 0, ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
    M.agentEU (payoffAndFirst s) b + k * (b - a) ^ 2 ≤ M.agentEU (payoffAndFirst s) a
def AgentChoiceQuadraticLowerBoundGiven (s : ℝ → Y₁ → ℝ) (a : ℝ) : Prop := ∃ K > 0, ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
    M.agentEU (payoffAndFirst s) a - K * (b - a) ^ 2 ≤ M.agentEU (payoffAndFirst s) b
def DiffUnderIntegralAtGiven (s : ℝ → Y₁ → ℝ) (a : ℝ) : Prop := Integrable (fun p => M.fa p.1 p.2 a) M.ν ∧
    Integrable (fun p => M.U (s p.1 p.2.1) * M.fa p.1 p.2 a) M.ν ∧ Integrable (fun p => M.G (p.1 - s p.1 p.2.1)
    * M.fa p.1 p.2 a) M.ν ∧ (∀ t, HasDerivWithinAt (fun b => M.payoffDist t b) (∫ p in Prod.fst ⁻¹' Iic t,
    M.fa p.1 p.2 a ∂M.ν) M.A a) ∧ HasDerivWithinAt (fun b => ∫ p, M.f p.1 p.2 b ∂M.ν) (∫ p,
    M.fa p.1 p.2 a ∂M.ν) M.A a ∧ HasDerivWithinAt (fun b => ∫ p, M.U (s p.1 p.2.1) * M.f p.1 p.2 b ∂M.ν) (∫ p,
    M.U (s p.1 p.2.1) * M.fa p.1 p.2 a ∂M.ν) M.A a ∧ HasDerivWithinAt (fun b => M.principalEU (payoffAndFirst s) b)
    (∫ p, M.G (p.1 - s p.1 p.2.1) * M.fa p.1 p.2 a ∂M.ν) M.A a
def Eq16GivenAt (a : ℝ) : Prop := ∃ hbar : ℝ → Y₁ → ℝ, ∀ᵐ p ∂M.ν, M.fa p.1 p.2 a / M.f p.1 p.2 a = hbar p.1 p.2.1
def InFootnote21ClassGiven : Prop := (∀ a ∈ M.A, M.Eq16GivenAt a) ∨ ∀ a ∈ M.A, ¬ M.Eq16GivenAt a
end SignalModel
end Papers.Holmstrom1979
open MeasureTheory Set Filter Topology
namespace Papers.Holmstrom1979
open scoped Classical in
noncomputable def dichotomousContract {Y : Type*} (Y₀ : Set Y) (u v : ℝ → ℝ) : ℝ → Y → ℝ := fun x y => if y ∈ Y₀
    then u x else v x
namespace SignalModel
def LikelihoodRatioContinuous {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] (M : SignalModel Y) :
    Prop := ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ (∀ x y, HasDerivWithinAt (fun b' => M.f x y b') (M.fa x y b) M.A b) ∧
    ContinuousOn (fun p : ℝ × Y => M.fa p.1 p.2 b / M.f p.1 p.2 b) {p | M.f p.1 p.2 b ≠ 0}
end SignalModel
end Papers.Holmstrom1979
open MeasureTheory Set Filter Topology
namespace Papers.Holmstrom1979
structure GeneralSignalModel (Y : Type*) [MeasurableSpace Y] where
  A : Set ℝ
  ν : Measure (ℝ × Y)
  H : ℝ → ℝ → ℝ
  G : ℝ → ℝ
  f : ℝ → Y → ℝ → ℝ
  fa : ℝ → Y → ℝ → ℝ
  faa : ℝ → Y → ℝ → ℝ
  c : ℝ
  d : ℝ
  Hbar : ℝ
namespace GeneralSignalModel
variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)
def InClass (σ : ℝ → Y → ℝ) : Prop := (∀ᵐ p ∂M.ν, σ p.1 p.2 ∈ Icc M.c (M.d + p.1)) ∧ ∀ b ∈ M.A, Integrable (fun p =>
    M.H (σ p.1 p.2) b * M.f p.1 p.2 b) M.ν
noncomputable def principalEU (σ : ℝ → Y → ℝ) (b : ℝ) : ℝ := ∫ p, M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 b ∂M.ν
noncomputable def agentEU (σ : ℝ → Y → ℝ) (b : ℝ) : ℝ := ∫ p, M.H (σ p.1 p.2) b * M.f p.1 p.2 b ∂M.ν
def IsFeasible (σ : ℝ → Y → ℝ) (a : ℝ) : Prop := M.InClass σ ∧ Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1
    p.2 a) M.ν ∧ M.Hbar ≤ M.agentEU σ a ∧ Rubinstein.Lecture03.IsArgmax (M.agentEU σ) M.A a
def IsSecondBest (s : ℝ → ℝ) (a : ℝ) : Prop := M.IsFeasible (payoffOnly s) a ∧ ∀ (s' : ℝ → ℝ) (a' : ℝ),
    M.IsFeasible (payoffOnly s') a' → M.principalEU (payoffOnly s') a' ≤ M.principalEU (payoffOnly s) a
def StrictlyParetoDominates (σ : ℝ → Y → ℝ) (a' : ℝ) (s : ℝ → ℝ) (a : ℝ) : Prop := M.InClass σ ∧ Integrable
    (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') M.ν ∧ Rubinstein.Lecture03.IsArgmax (M.agentEU σ) M.A a' ∧
    M.principalEU (payoffOnly s) a < M.principalEU σ a' ∧ M.agentEU (payoffOnly s) a < M.agentEU σ a'
def Density : Prop := ∀ b ∈ M.A, Integrable (fun p => M.f p.1 p.2 b) M.ν ∧ ∫ p, M.f p.1 p.2 b ∂M.ν = 1
noncomputable def payoffDist (t b : ℝ) : ℝ := ∫ p in Prod.fst ⁻¹' Iic t, M.f p.1 p.2 b ∂M.ν
def FaNonpos : Prop := ∀ b ∈ M.A, ∀ t, ∃ D, HasDerivWithinAt (fun b' => M.payoffDist t b') D M.A b ∧ D ≤ 0
def DerivsWellDefined : Prop := ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ ∀ x y, HasDerivWithinAt (fun b' => M.f x y b')
    (M.fa x y b) M.A b ∧ HasDerivWithinAt (fun b' => M.fa x y b') (M.faa x y b) M.A b
def Eq16At (a : ℝ) : Prop := ∃ hbar : ℝ → ℝ, ∀ᵐ p ∂M.ν, M.fa p.1 p.2 a / M.f p.1 p.2 a = hbar p.1
def InFootnote21Class : Prop := (∀ a ∈ M.A, M.Eq16At a) ∨ ∀ a ∈ M.A, ¬ M.Eq16At a
def PrincipalConcave : Prop := Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧ ∀ w, deriv (deriv M.G) w ≤ 0
def StrictlyInsideBand (s : ℝ → ℝ) : Prop := ∀ᵐ p ∂M.ν, M.c < s p.1 ∧ s p.1 < M.d + p.1
def PrincipalMarginalUtilityPos : Prop := ∀ᵐ p ∂M.ν, ∀ t ∈ Icc M.c (M.d + p.1), 0 < deriv M.G (p.1 - t)
def AgentRiskAverse : Prop := ∀ b ∈ M.A, Differentiable ℝ (fun w => M.H w b) ∧ Differentiable ℝ (deriv (fun w => M.H w
    b)) ∧ ∀ w, deriv (deriv (fun w => M.H w b)) w < 0
def MarginalDisutilityPos : Prop := ∀ w, ∀ b ∈ M.A, DifferentiableWithinAt ℝ (fun b' => M.H w b') M.A b ∧
    derivWithin (fun b' => M.H w b') M.A b < 0
def AgentMarginalUtilityPosAt (s : ℝ → ℝ) (a : ℝ) : Prop := ∀ᵐ p ∂M.ν, 0 < deriv (fun w => M.H w a) (s p.1)
def AgentMarginalUtilityDifferentiableAt (s : ℝ → ℝ) (a : ℝ) : Prop := ∀ᵐ p ∂M.ν, DifferentiableWithinAt ℝ (fun q :
    ℝ × ℝ => deriv (fun w => M.H w q.2) q.1) (univ ×ˢ M.A) (s p.1, a)
def AgentChoiceWellSeparated (s : ℝ → ℝ) (a : ℝ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ b ∈ M.A, ε ≤ |b - a| →
    M.agentEU (payoffOnly s) b + δ ≤ M.agentEU (payoffOnly s) a
def AgentChoiceQuadraticGrowth (s : ℝ → ℝ) (a : ℝ) : Prop := ∃ k > 0, ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
    M.agentEU (payoffOnly s) b + k * (b - a) ^ 2 ≤ M.agentEU (payoffOnly s) a
def AgentChoiceQuadraticLowerBound (s : ℝ → ℝ) (a : ℝ) : Prop := ∃ K > 0, ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
    M.agentEU (payoffOnly s) a - K * (b - a) ^ 2 ≤ M.agentEU (payoffOnly s) b
def DiffUnderIntegralAt (s : ℝ → ℝ) (a : ℝ) : Prop := Integrable (fun p => M.fa p.1 p.2 a) M.ν ∧ Integrable (fun
    p => M.H (s p.1) a * M.fa p.1 p.2 a) M.ν ∧ Integrable (fun p => M.G (p.1 - s p.1) * M.fa p.1 p.2 a) M.ν ∧
    (∀ t, HasDerivWithinAt (fun b => M.payoffDist t b) (∫ p in Prod.fst ⁻¹' Iic t, M.fa p.1 p.2 a ∂M.ν) M.A a) ∧
    HasDerivWithinAt (fun b => ∫ p, M.f p.1 p.2 b ∂M.ν) (∫ p, M.fa p.1 p.2 a ∂M.ν) M.A a ∧ HasDerivWithinAt
    (fun b => ∫ p, M.H (s p.1) a * M.f p.1 p.2 b ∂M.ν) (∫ p, M.H (s p.1) a * M.fa p.1 p.2 a ∂M.ν) M.A a ∧
    HasDerivWithinAt (fun b => M.principalEU (payoffOnly s) b) (∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) M.A a
def ZeroFreeAlongActions : Prop := ∀ᵐ p ∂M.ν, ∀ b ∈ M.A, 0 < M.f p.1 p.2 b
end GeneralSignalModel
end Papers.Holmstrom1979

set_option warn.sorry false

open MeasureTheory Set Filter Topology Papers.Holmstrom1979
open Rubinstein.Lecture01 Rubinstein.Lecture02 Rubinstein.Lecture03 Rubinstein.Lecture04

theorem HolmstromRefutations.L04.L04_C12_false : ¬ (∀ {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ),
    Represents w u → IsDifferentiableUtility u → IsStronglyIncreasingOnOrthant u → IsQuasiconcaveOnOrthant u →
    w.IsDifferentiable) := by
  sorry

theorem HolmstromRefutations.R1.R1_false : ¬ (∀ {Y : Type} [MeasurableSpace Y] (N : GeneralSignalModel Y), N.Density →
    N.DerivsWellDefined → N.FaNonpos → N.InFootnote21Class → N.PrincipalConcave → ∀ (t : ℝ → ℝ) (a : ℝ),
    N.IsSecondBest t a → (∀ b, IsArgmax (N.agentEU (payoffOnly t)) N.A b → b = a) → a ∈ interior N.A →
    N.StrictlyInsideBand t → N.PrincipalMarginalUtilityPos → IsPreconnected N.A → N.AgentRiskAverse →
    N.MarginalDisutilityPos → N.AgentMarginalUtilityPosAt t a → N.AgentMarginalUtilityDifferentiableAt t a →
    N.AgentChoiceWellSeparated t a → N.AgentChoiceQuadraticGrowth t a → N.AgentChoiceQuadraticLowerBound t a →
    N.DiffUnderIntegralAt t a → N.ZeroFreeAlongActions → IsInformative N.A N.ν N.f → ∃ (σ : ℝ → Y → ℝ) (a' : ℝ),
    N.StrictlyParetoDominates σ a' t a) := by
  sorry

theorem HolmstromRefutations.H79.R3_conc_false : ¬ (∀ {n : ℕ} (N : SignalModel (Fin n → ℝ)) (s : ℝ → ℝ) (a : ℝ), N.IsSecondBest s a →
    (∀ b, IsArgmax (N.agentEU (payoffOnly s)) N.A b → b = a) → a ∈ interior N.A → N.LikelihoodRatioContinuous →
    (Differentiable ℝ N.U ∧ Differentiable ℝ (deriv N.U) ∧ ∀ z, deriv (deriv N.U) z < 0) → (Differentiable ℝ N.G ∧
    Differentiable ℝ (deriv N.G) ∧ ∀ z, deriv (deriv N.G) z ≤ 0) → (∀ b ∈ N.A, Integrable (fun z => N.f z.1 z.2
    b) N.ν ∧ ∫ z, N.f z.1 z.2 b ∂N.ν = 1) → (∀ b ∈ N.A, ∀ᵐ z ∂N.ν, 0 < N.f z.1 z.2 b) → N.MarginalDisutilityPos →
    N.FaNonpos → IsPreconnected N.A → N.AgentMarginalUtilityNonneg → N.InFootnote21Class → N.StrictlyInsideBand s →
    (∃ (σ : ℝ → (Fin n → ℝ) → ℝ) (a' : ℝ), N.StrictlyParetoDominates σ a' s a) → ∃ Y₀ : Set (Fin n → ℝ),
    MeasurableSet Y₀ ∧ ∃ (u v : ℝ → ℝ) (a' : ℝ), N.StrictlyParetoDominates (dichotomousContract Y₀ u v) a' s a) := by
  sorry

theorem HolmstromRefutations.P3.P3_false : ¬ (∀ {Y : Type} [MeasurableSpace Y] (N : SignalModel Y) (_hM : N.Standing) (_hV :
    N.MarginalDisutilityPos) (_hFa : N.FaNonpos) (_hFa' : N.FaNegSomewhere) (_h21 : N.InFootnote21Class) (s : ℝ → ℝ)
    (a : ℝ) (_hsb : N.IsSecondBest s a) (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (N.agentEU (payoffOnly s)) N.A
    b → b = a) (_hinterior : a ∈ interior N.A) (_hband : N.StrictlyInsideBand s) (_hG : N.PrincipalMarginalUtilityPos)
    (_hA : IsPreconnected N.A) (_hU : N.AgentMarginalUtilityNonneg) (_hsep : N.AgentChoiceWellSeparated s a) (_hquad :
    N.AgentChoiceQuadraticGrowth s a) (_hquadlb : N.AgentChoiceQuadraticLowerBound s a) (_hreg : N.DiffUnderIntegralAt
    s a) (_hzf : N.ZeroFreeAlongActions), (∃ (σ : ℝ → Y → ℝ) (a' : ℝ), N.StrictlyParetoDominates σ a' s a) ↔
    IsInformative N.A N.ν N.f) := by
  sorry

theorem HolmstromRefutations.P3.R4_P_conc_false : ¬ (∀ {Y₁ Y₂ : Type} [MeasurableSpace (Y₁ × Y₂)] (N : SignalModel (Y₁ × Y₂)) (s :
    ℝ → Y₁ → ℝ) (a : ℝ) (_hsb : N.IsSecondBestGiven s a) (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (N.agentEU
    (payoffAndFirst s)) N.A b → b = a) (_hinterior : a ∈ interior N.A) (_hriskAverse : Differentiable ℝ N.U ∧
    Differentiable ℝ (deriv N.U) ∧ ∀ w, deriv (deriv N.U) w < 0) (_hprincipalConcave : Differentiable ℝ N.G ∧
    Differentiable ℝ (deriv N.G) ∧ ∀ w, deriv (deriv N.G) w ≤ 0) (_hV : N.MarginalDisutilityPos) (_hFa : N.FaNonpos)
    (_hdensity : ∀ b ∈ N.A, Integrable (fun p => N.f p.1 p.2 b) N.ν ∧ ∫ p, N.f p.1 p.2 b ∂N.ν = 1) (_hderivs : ∀ b ∈
    N.A, AccPt b (𝓟 N.A) ∧ ∀ x y, HasDerivWithinAt (fun b' => N.f x y b') (N.fa x y b) N.A b ∧ HasDerivWithinAt (fun
    b' => N.fa x y b') (N.faa x y b) N.A b) (_h21g : N.InFootnote21ClassGiven) (_hband : N.StrictlyInsideBandGiven s)
    (_hG : N.PrincipalMarginalUtilityPos) (_hA : IsPreconnected N.A) (_hU : N.AgentMarginalUtilityNonneg)
    (_hsep : N.AgentChoiceWellSeparatedGiven s a) (_hquad : N.AgentChoiceQuadraticGrowthGiven s a)
    (_hquadlb : N.AgentChoiceQuadraticLowerBoundGiven s a) (_hreg : N.DiffUnderIntegralAtGiven s a) (_hzf :
    N.ZeroFreeAlongActions), (∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), N.StrictlyParetoDominatesGiven σ a' s a) ↔
    IsInformativeGiven N.A N.ν N.f) := by
  sorry
