/-
Holmström (1979), §5: the *Definition:* of an informative and a noninformative signal, and
*Remarks:* (4).

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §4's signal model, printed p. 82; *Definition:*, printed p. 84;
*Remarks:* (4), printed p. 86. Full reference: `papers/README.md`.

Faithfulness records: entries `H79-D1` and `H79-R4` in `ledger/paper-reference/Holmstrom1979.md`.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open MeasureTheory

namespace Papers.Holmstrom1979

variable {Y : Type*} [MeasurableSpace Y]

/-- The signal with values in `Y`, whose joint density-or-mass with the payoff is `f` (read
`f x y a`) relative to the reference measure `ν`, is *noninformative*: there are `g` and `h` such
that, at every action `a ∈ A`, `f x y a = g x y * h x a` for `ν`-almost every `(x, y)`.

**Election** (`P-55`): (17) prints no quantifier over the action `a`; the elected reading is one
pair `g`, `h` for every `a ∈ A`, the null set allowed to depend on `a`, and the readings considered
and not taken are the factorization at a single action, a pair `g`, `h` per action, and one null
set for all actions.

**Election** (`P-54`): the almost-every clause of (17) names no measure; the elected reading is
`ν`, the reference measure with respect to which `f(·,·,a)` is `F(·,·,a)`'s density-or-mass, one
measure free of the action, a measure for the product of the inferred `Real.measurableSpace` on
the payoff and the `[MeasurableSpace Y]` instance, and the readings considered and not taken are
Lebesgue measure on the `(x, y)`-plane and the law `F(·,·,a)` at each action. -/
def IsNoninformative (A : Set ℝ) (ν : Measure (ℝ × Y)) (f : ℝ → Y → ℝ → ℝ) : Prop :=
  ∃ (g : ℝ → Y → ℝ) (h : ℝ → ℝ → ℝ), ∀ a ∈ A, ∀ᵐ p ∂ν, f p.1 p.2 a = g p.1 p.2 * h p.1 a

/-- The signal is *informative* about the action: `IsNoninformative A ν f` fails. -/
def IsInformative (A : Set ℝ) (ν : Measure (ℝ × Y)) (f : ℝ → Y → ℝ → ℝ) : Prop :=
  ¬ IsNoninformative A ν f

/-! ### *Remarks:* (4) — an additional signal `y₂` when a signal `y₁` is already observed -/

section AdditionalSignal

variable {Y₁ Y₂ : Type*} [MeasurableSpace (Y₁ × Y₂)]

/-- The signal `(y₁, y₂)` with values in `Y₁ × Y₂`, whose joint density-or-mass with the payoff is
`f` (read `f x (y₁, y₂) a`) relative to the reference measure `ν`, has its second component `y₂`
*noninformative given* its first component `y₁`: there are `h` and `g` such that, at every action
`a ∈ A`, `f x (y₁, y₂) a = h x y₁ a * g x y₁ y₂` for `ν`-almost every `(x, (y₁, y₂))`.

**Election** (`P-55`): the display of *Remarks:* (4) prints no quantifier over the action `a`; the
elected reading is one pair `h`, `g` for every `a ∈ A`, the null set allowed to depend on `a`, and
the readings considered and not taken are the factorization at a single action, a pair `h`, `g`
per action, and one null set for all actions.

**Election** (`P-55`): the display of *Remarks:* (4) prints no quantifier over the point
`(x, y₁, y₂)`; the elected reading is `ν`-almost every point, `ν` the reference measure with
respect to which `f(·,·,a)` is `F(·,·,a)`'s density-or-mass, one measure free of the action, a
measure for the product of the inferred `Real.measurableSpace` on the payoff and the
`[MeasurableSpace (Y₁ × Y₂)]` instance, and the readings considered and not taken are every point,
Lebesgue measure on the `(x, y₁, y₂)`-space, and the law `F(·,·,a)` at each action.

**Election** (`P-55`): the display of *Remarks:* (4) prints no quantifier over `h` and `g`; the
elected reading is real-valued `h` of `(x, y₁, a)` and `g` of `(x, y₁, y₂)` with no sign
condition, and the readings considered and not taken are `h` and `g` required nonnegative. -/
def IsNoninformativeGiven (A : Set ℝ) (ν : Measure (ℝ × (Y₁ × Y₂)))
    (f : ℝ → Y₁ × Y₂ → ℝ → ℝ) : Prop :=
  ∃ (h : ℝ → Y₁ → ℝ → ℝ) (g : ℝ → Y₁ → Y₂ → ℝ), ∀ a ∈ A, ∀ᵐ p ∂ν,
    f p.1 p.2 a = h p.1 p.2.1 a * g p.1 p.2.1 p.2.2

/-- The second component `y₂` of the signal is *informative given* its first component `y₁`:
`IsNoninformativeGiven A ν f` fails.

**Election** (`P-55`): the display of *Remarks:* (4) prints no quantifier over `h` and `g`; the
elected reading is that no `h`, `g` give `f = h·g`, the factorization of `IsNoninformativeGiven`,
and the readings considered and not taken are, for given `h` and `g`, `f ≠ h·g` at some action of
`A` on a set of positive `ν`-measure, `f ≠ h·g` at some action of `A` at some point, and `f ≠ h·g`
at every action of `A` and every point. -/
def IsInformativeGiven (A : Set ℝ) (ν : Measure (ℝ × (Y₁ × Y₂)))
    (f : ℝ → Y₁ × Y₂ → ℝ → ℝ) : Prop :=
  ¬ IsNoninformativeGiven A ν f

end AdditionalSignal

end Papers.Holmstrom1979
