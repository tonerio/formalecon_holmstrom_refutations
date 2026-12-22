/-
Lecture 4 — Consumer Preferences: continuity of a preference relation.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the *Continuity* subsection of Lecture 4 (printed p. 49,
PDF p. 59): continuity of a preference relation `≿` on the commodity space
`X = ℝ^K₊` (`WeakPreference.IsContinuous`, this file). The book:

> "We will use the topological structure of `ℝ^K₊` (with the standard distance
> function `d`) in order to apply the definition of continuity discussed in
> Lecture 2. We say that the preferences `≿` satisfy *continuity* if for all
> `a, b ∈ X`, `a ≻ b` implies that there is an `ε > 0` such that `x ≻ y` for any
> `x` and `y` such that `d(x, a) < ε` and `d(y, b) < ε`."

This is the single-`ε` open-ball form of continuity (Lecture 2's "C1"), specialized
to `X = ℝ^K₊` with the standard (Euclidean) distance.

This is the second Lecture-4 concept file. Continuity is a distinct concept from
monotonicity (its own book subsection, and — as in Lecture 2 — a topological property
rather than an order property), so it lives in its own file, reusing the commodity
space `nonnegOrthant` and the preference world (`WeakPreference`, `WeakPreference.Strict`)
defined earlier (CLAUDE.md §2.3, §3.1 — grow on demand). It imports
`Rubinstein.Lecture04.Monotonicity` for the commodity space `nonnegOrthant`; the
dependency runs one way (CLAUDE.md §3.3, Continuity on the commodity space).

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture04.Monotonicity` supplies
`nonnegOrthant` (and transitively `WeakPreference` / `WeakPreference.Strict`);
`Mathlib.Analysis.Real.Sqrt` supplies `Real.sqrt` and
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` the finite sum `∑ k, …` — the two
pieces of the explicit Euclidean distance.
-/

import Rubinstein.Lecture04.Monotonicity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Rubinstein.Lecture04

open Rubinstein.Lecture01

/-!
## Continuity of a preference relation (Lecture 4, printed p. 49, Definition)

The book (printed p. 49, the "Continuity" subsection) defines: a preference relation
`≿` on the commodity space `X = ℝ^K₊` **satisfies continuity** iff

> for all `a, b ∈ X`, if `a ≻ b`, then there is an `ε > 0` such that for any `x, y`
> with `d(x, a) < ε` and `d(y, b) < ε`, one has `x ≻ y`.

This is a **property of a preference relation** (a predicate on `≿`), not a claim to
be proven. Its logical shape is `∀ a b, a ≻ b → ∃ ε > 0, ∀ x y, (d(x,a) < ε ∧
d(y,b) < ε) → x ≻ y`: the inner implication is one-directional, and a **single** `ε`
serves both balls. Reading: if `a` is strictly preferred to `b`, "small" deviations
from `a` or `b` (within one common radius `ε`) do not change the strict ordering.

### Encoding

* `≿` is the book's preference relation on `X`, modeled by `WeakPreference
  ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive, complete on
  distinct pairs, transitive — the standing "preference relation" assumption, borne by
  the *type* of the input, not an extra hypothesis of this definition). Continuity is
  the property being *defined* of such a `≿`; the definiens references only `≿`, its
  induced strict `≻`, and `d`, so it imposes no further condition on `≿` (extractor
  flag D — completeness/transitivity are carried by the type, not used by the definiens).
* `x ≻ y` is the induced strict preference `w.Strict x y` (`L01`,
  `WeakPreference.Strict`: `w.rel x y ∧ ¬ w.rel y x`) — Rubinstein's strict `≻`, the
  same rendering used by `L04-D1`/`L04-D2`/`L04-D3` and by the book's plain `≻` glyph
  on this page. (For a genuine preference relation `w.Strict a b ⟺ ¬ w.rel b a`, via
  reflexivity + completeness, so this coincides with the `¬ (b ≿ a)` parenthetical the
  book gives for `≻` inside Lecture 2's C1 — the extractor's rendering; the two are the
  same predicate here. We use the canonical `w.Strict`, matching the book's `≻` glyph
  and the sibling definitions.)
* `d(x, a) < ε` is `Real.sqrt (∑ k, (x.val k - a.val k) ^ 2) < ε`, the **standard
  Euclidean (L2) distance** on `ℝ^K` written out (the book's "standard distance
  function `d`", extractor flag C). This is the **same** encoding of `d` chosen for
  `L04-D3` (`IsNonsatiatedAt`) on this same page: the explicit formula
  `Real.sqrt (∑ (xₖ - aₖ)²)` **is** the Euclidean distance (`EuclideanSpace.dist_eq`),
  rather than Mathlib's `EuclideanSpace.dist`, so no `WithLp` / inner-product retyping is
  needed.
  Mathematically the choice of standard norm is immaterial: continuity is a topological
  property, and on finite-dimensional `ℝ^K` all norms are equivalent, so the predicate
  is the same under the L1, L2, or L∞ metric; we use L2 to match the book's stated `d`
  literally, consistently with `L04-D3`.
* A **single `ε`** serves both distance conditions, exactly as the book writes it
  ("there is an `ε > 0` such that … `d(x, a) < ε` and `d(y, b) < ε`", extractor flag A).
  Lecture 2's C1 (`WeakPreference.Continuous`, `L02-D3`) uses *two independently chosen*
  ball radii `rₐ, r_b`; the single-`ε` form here is equivalent (take `ε = min rₐ r_b`,
  and conversely), and the book states this Lecture-4 continuity *is* "the definition of
  continuity discussed in Lecture 2". We transcribe the Lecture-4 single-`ε` form **as
  written** (the faithful default, CLAUDE.md §6.1); the equivalence with Lecture 2's C1
  is a separate result the book gestures at, not this Definition.
* The inner `x, y` range over `X = ↥(nonnegOrthant K)` (extractor flag B — the book
  writes "for any `x` and `y` such that …" without restating the domain; since `d` is on
  `X` this is forced).

### Naming

Named `WeakPreference.IsContinuous` — the `Is`-prefix convention of this Lecture-4 file
(`IsMonotone`, `IsStronglyMonotone`, `IsNonsatiatedAt`), dot-namespaced on the relation
so it reads `w.IsContinuous`. Distinct from Lecture 2's `WeakPreference.Continuous`
(the two-radius C1 form on a general `[MetricSpace X]`) and `WeakPreference.ContinuousGraph`
(C2), and clear of Mathlib's `_root_.Continuous`.

`K : ℕ` is left a free datum (no `K ≥ 1`): a definition has no conclusion to weaken, so
staying `K`-general is the faithful choice, matching `L04-D1`/`L04-D2`/`L04-D3`.
-/

/-- **Continuity of a preference relation** (Lecture 4, printed p. 49, Definition). A
preference relation `w` (`≿`) on the commodity space `X = ℝ^K₊` **satisfies continuity**
iff

* `∀ a b, a ≻ b → ∃ ε > 0, ∀ x y, (d(x, a) < ε ∧ d(y, b) < ε) → x ≻ y`,

where `d` is the standard Euclidean distance `d(x, a) = √(∑ₖ (xₖ - aₖ)²)` and `x ≻ y`
is the induced strict preference `WeakPreference.Strict`. A **single** `ε` serves both
balls (the book's single-`ε` form). Reading: if `a` is strictly preferred to `b`, small
deviations (within one common radius `ε`) from `a` or `b` do not change the strict
ordering.

This is the single-`ε` open-ball ("C1") form of continuity specialized to `ℝ^K₊`. See
the section docstring and ledger `L04-D4` for the encoding — in particular why `d` is
the explicit Euclidean formula (not `EuclideanSpace.dist`), why the relation is the
strict `w.Strict` (coinciding with the C1 parenthetical `¬ (b ≿ a)` for a
preference), and why a single `ε` (not two independent radii) is used. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsContinuous {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) : Prop :=
  ∀ a b : ↥(nonnegOrthant K), w.Strict a b →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x y : ↥(nonnegOrthant K),
        (Real.sqrt (∑ k, (x.val k - a.val k) ^ 2) < ε ∧
          Real.sqrt (∑ k, (y.val k - b.val k) ^ 2) < ε) →
        w.Strict x y

/-!
## A reusable bridge — a continuous utility induces a continuous preference

Preferences are repeatedly built in this project by choosing a real-valued *score* `u` on
`X = ℝ^K₊` and declaring `x ≿ y` to mean `u(x) ≥ u(y)`. For such a preference, topological
continuity of `u` already delivers the `L04-D4` continuity defined above, by one argument
that does not depend on which `u` was chosen. It is recorded once here, at the definition it
discharges, rather than re-derived at each construction site.
-/

/-- (Internal helper, not a book item.) **A preference represented by a continuous utility
satisfies `L04-D4` continuity.** If `u : X → ℝ` is continuous for the ambient topology on
`X = ℝ^K₊` and `≿` is the relation `u(x) ≥ u(y)`, then `≿` satisfies `IsContinuous`.

The hypothesis `hw` is `Rubinstein.Lecture02.Represents w u` written out; a representation
proof can be passed for it directly. It is spelled out rather than imported so that this
file's import closure stays narrow (`CLAUDE.md` §3.4).

Proof. `a ≻ b` unfolds to `u(b) < u(a)`, so `δ = (u(a) − u(b))/2 > 0`; metric continuity of
`u` at `a` and at `b` supplies radii `ρₐ`, `ρ_b`, and the single radius `ε = min ρₐ ρ_b`
serves both of the book's balls. The book's radius is the **explicit Euclidean** distance
`√(∑ₖ (xₖ − aₖ)²)` while the subtype carries the ambient `Pi` (sup) metric, and the two are
bridged by `dist p q ≤ √(∑ₖ (pₖ − qₖ)²)`, proved coordinatewise from `Finset.single_le_sum`
(`notes/lean-gotchas.md` gotcha 36). Then `u(x) > u(a) − δ = u(b) + δ > u(y)`, which is
`x ≻ y`. -/
theorem isContinuous_of_continuous_utility {K : ℕ} {u : ↥(nonnegOrthant K) → ℝ}
    (hu : Continuous u) {w : WeakPreference ↥(nonnegOrthant K)}
    (hw : ∀ x y, w.rel x y ↔ u x ≥ u y) : w.IsContinuous := by
  -- Strict preference under `w` is exactly a strict inequality of scores.
  have hstrict : ∀ x y : ↥(nonnegOrthant K), w.Strict x y ↔ u y < u x := by
    intro x y
    constructor
    · rintro ⟨_, h2⟩
      exact lt_of_not_ge (fun h => h2 ((hw y x).mpr h))
    · intro h
      exact ⟨(hw x y).mpr (le_of_lt h),
        fun hc => absurd ((hw y x).mp hc) (not_le_of_gt h)⟩
  intro a b hab
  rw [hstrict] at hab
  -- Half the score gap is the target tolerance at each of the two centres.
  set δ : ℝ := (u a - u b) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨ρa, hρa, hballa⟩ := (Metric.continuous_iff.mp hu) a δ hδpos
  obtain ⟨ρb, hρb, hballb⟩ := (Metric.continuous_iff.mp hu) b δ hδpos
  refine ⟨min ρa ρb, lt_min hρa hρb, ?_⟩
  rintro x y ⟨hxa, hyb⟩
  rw [hstrict]
  -- The ambient (sup) distance is dominated by the book's Euclidean radius, so a point
  -- inside the book's ball is inside the metric ball the continuity of `u` speaks about.
  have hsup : ∀ p q : ↥(nonnegOrthant K),
      dist p q ≤ Real.sqrt (∑ k, (p.val k - q.val k) ^ 2) := by
    intro p q
    rw [Subtype.dist_eq, dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro k
    rw [Real.dist_eq, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => (p.val k - q.val k) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k))
  have hdxa : dist x a < ρa :=
    lt_of_le_of_lt (hsup x a) (lt_of_lt_of_le hxa (min_le_left _ _))
  have hdyb : dist y b < ρb :=
    lt_of_le_of_lt (hsup y b) (lt_of_lt_of_le hyb (min_le_right _ _))
  have hua : dist (u x) (u a) < δ := hballa x hdxa
  have hub : dist (u y) (u b) < δ := hballb y hdyb
  rw [Real.dist_eq] at hua hub
  have h1 : u a - δ < u x := by have := (abs_lt.mp hua).1; linarith
  have h2 : u y < u b + δ := by have := (abs_lt.mp hub).2; linarith
  -- The two tolerances meet exactly at the midpoint of the score gap.
  have hmid : u a - δ = u b + δ := by rw [hδ]; ring
  linarith

end Rubinstein.Lecture04
