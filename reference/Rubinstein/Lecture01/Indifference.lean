/-
Lecture 1 — Indifference.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the induced *indifference* relation `∼` and *strict
preference* relation `≻` of a Definition-2 preference `≽` (`WeakPreference`, built
in `Preferences.lean`):

* the **indifference relation** `x ∼ y :⟺ (x ≽ y ∧ y ≽ x)` (Lecture 1, Summary,
  printed p. 9) — the symmetric part of `≽`;
* the **strict preference relation** `x ≻ y :⟺ (x ≽ y ∧ ¬ y ≽ x)` (Lecture 1,
  Summary, printed p. 9) — the asymmetric part of `≽` (used by the Problem-Set-1
  Problem-3 menu properties in `Menus.lean`).

This file imports `Preferences.lean` and builds on `WeakPreference` (Definition 2);
the dependency runs one way (CLAUDE.md §3.3).

Import narrowly (CLAUDE.md §3.4): add the specific `Mathlib.*` modules each item
needs — never a bare `import Mathlib`.
-/

import Rubinstein.Lecture01.Preferences
import Mathlib.Data.Set.Basic

namespace Rubinstein.Lecture01

variable {X : Type*}

/-!
## The indifference relation `∼` induced by a preference `≽` (Lecture 1, Summary, p. 9)

The book's Summary (printed p. 9) defines, for a preference relation `≽` on `X`,
the induced indifference relation:

> *"Denote … `x ∼ y` when `x ≽ y` and `y ≽ x`."*

So `∼` is the **symmetric part** of the weak relation `≽ = w.rel`. Problem 1 uses
`∼` (via `I(x) = { y | y ∼ x }`) without restating it, relying on this Summary
definition. We render it as a first-class `def` on `WeakPreference` (CLAUDE.md
§2.2), literally as the book states it — no typeclass on `X`, no extra condition.
-/

/-- The **indifference relation** `∼` induced by a Definition-2 preference `w`
(Lecture 1, Summary, printed p. 9): `x ∼ y` iff `x ≽ y` and `y ≽ x` — the
symmetric part of the weak relation `w.rel`. This is the exact book definition,
carrying no hypothesis on `X`. -/
def WeakPreference.Indiff (w : WeakPreference X) (x y : X) : Prop :=
  w.rel x y ∧ w.rel y x

/-- The **strict preference relation** `≻` induced by a Definition-2 preference `w`
(Lecture 1, Summary, printed p. 9): `x ≻ y` iff `x ≽ y` and not `y ≽ x` — the
asymmetric part of the weak relation `w.rel`. This is the exact book definition
(*"Denote `x ≻ y` when both `x ≽ y` and not `y ≽ x`"*), carrying no hypothesis on
`X`. It is the companion of `WeakPreference.Indiff` and is used, e.g., by the
Problem-Set-1 Problem-3 menu properties. -/
def WeakPreference.Strict (w : WeakPreference X) (x y : X) : Prop :=
  w.rel x y ∧ ¬ w.rel y x

/-!
## Basic order properties of the strict relation `≻` (Lecture 1, Summary, p. 9)

The strict relation `≻ = WeakPreference.Strict` is the asymmetric part of `≽`. From
the two `WeakPreference` laws it is used with — reflexivity (`w.refl`) and
transitivity (`w.trans`) — it inherits the expected strict-order properties:
irreflexivity, asymmetry, and transitivity. These are elementary, reusable facts
(they do not depend on completeness), used e.g. by the Problem-Set-1 Problem-3 menu
argument in `Menus.lean`; they are stated here, at the definition of `≻`.
-/

/-- **Irreflexivity of `≻`** (Lecture 1, Summary, p. 9): no element is strictly
preferred to itself. Immediate from `w.rel a a` (`w.refl`) contradicting the
`¬ w.rel a a` component of `a ≻ a`. -/
theorem WeakPreference.Strict.irrefl (w : WeakPreference X) (a : X) :
    ¬ w.Strict a a := fun h => h.2 (w.refl a)

/-- **Asymmetry of `≻`** (Lecture 1, Summary, p. 9): if `a ≻ b` then not `b ≻ a`.
From `a ≻ b := (a ≽ b ∧ ¬ b ≽ a)`, the `¬ b ≽ a` component refutes the `b ≽ a`
component of `b ≻ a`. -/
theorem WeakPreference.Strict.asymm (w : WeakPreference X) {a b : X}
    (h : w.Strict a b) : ¬ w.Strict b a := fun h' => h.2 h'.1

/-- **Transitivity of `≻`** (Lecture 1, Summary, p. 9): if `a ≻ b` and `b ≻ c` then
`a ≻ c`. The weak part is `w.trans`; the strict part `¬ c ≽ a` follows because
`c ≽ a` with `a ≽ b` would give `c ≽ b`, contradicting `b ≻ c`. -/
theorem WeakPreference.Strict.trans (w : WeakPreference X) {a b c : X}
    (hab : w.Strict a b) (hbc : w.Strict b c) : w.Strict a c :=
  ⟨w.trans a b c hab.1 hbc.1, fun hca => hbc.2 (w.trans c a b hca hab.1)⟩

end Rubinstein.Lecture01
