/-
Lecture 4 — Consumer Preferences: algebraic linear orderings on the commodity space.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the subsection *Euclidean Space with Algebraic Linear
Orderings* of Lecture 4 (printed p. 56, PDF p. 66). Given a nonzero "value vector"
`v`, the **algebraic linear ordering** `≥_v` on the commodity space `X = ℝ^K₊`
scores each bundle by the Euclidean value `v·x = Σ_k v_k x_k` and ranks bundles by
that scalar (`x ≥_v y ⟺ v·x ≥ v·y`); **`Ψ`** is the family of all such orderings.
`Ψ` is introduced in the book solely as the concrete criteria family later fed to
the Λ-convexity framework — the *Ψ-convexity* Claim (a separate downstream item)
asserts a preference is convex in the standard sense iff it is `Ψ`-convex.

This is its own book subsection and its own concept — the "special orderings via a
value vector" perspective, distinct from monotonicity / continuity / convexity /
Λ-convexity — so it lives in its own concept file (CLAUDE.md §2.3, §3.1 — grow on
demand). It reuses the commodity space `nonnegOrthant` of `Monotonicity.lean`
unchanged; the dependency runs one way (CLAUDE.md §3.3).

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture04.Monotonicity` supplies the
commodity space `nonnegOrthant K` (the standing `X = ℝ^K₊`) together with the
`Finset` big-operator `∑` and the real-number arithmetic used to write the value
`v·x` — no bare `import Mathlib`.
-/

import Rubinstein.Lecture04.Monotonicity

namespace Rubinstein.Lecture04

variable {K : ℕ}

/-!
## Algebraic linear orderings `≥_v` and the family `Ψ` (Lecture 4, printed p. 56, PDF p. 66)

The book (printed p. 56, subsection *Euclidean Space with Algebraic Linear
Orderings*):

> Let `X` be the set of bundles. For any vector `v ≠ 0`, define the algebraic linear
> ordering `≥_v` as `x ≥_v y` if `v · x ≥ v · y`. That is, the bundles are evaluated
> by the "value vector" `v`. Let `Ψ` be the set of all algebraic linear orderings.

### The value vector `v` and the inner product `v·x`

* `v : Fin K → ℝ` is a **value vector**, required only to be **nonzero** (`v ≠ 0`).
  It is a raw vector of `ℝ^K`, **not** restricted to the nonnegative orthant:
  negative components are admissible and essential — the downstream Ψ-convexity
  argument obtains `≥_v` from a *separating hyperplane* whose normal need not lie in
  the positive orthant (extractor's `[VERIFIED — v any nonzero real vector]`). So no
  nonnegativity condition is placed on `v` (CLAUDE.md §7 red line 4).
* `v·x = Σ_k v_k x_k` is the standard Euclidean inner product, rendered as the
  **explicit finite sum** `∑ k, v k * x.val k` (`linearValue`), not
  `Matrix.dotProduct` / `EuclideanSpace.inner` — matching the sibling files'
  explicit-formula convention (the Euclidean distance in `L04-D3`/`L04-D4` is
  likewise the explicit `Real.sqrt (∑ …)`, not `EuclideanSpace.dist`), which keeps
  the `Fin K → ℝ`-subtype carrier free of any inner-product-space typeclass and the
  imports light.

### Weak `≥_v`, its strict part `>_v`, and how `Ψ` stores its members

The book **defines** the **weak** ordering `≥_v` (`v·x ≥ v·y`) and names `Ψ` "the
set of all algebraic linear orderings". Note "linear ordering" is loose here: `≥_v`
is reflexive, transitive, and complete (total) but **not** antisymmetric — distinct
bundles on a level set `v·x = c` are `≥_v`-equivalent — so it is a *complete
preorder* (weak order), not an antisymmetric linear order (extractor `[NOTE]`; do
not over-model as antisymmetric).

**Design call — `Ψ` stores the strict parts `>_v`, not the weak `≥_v`.** `Ψ` exists
in the book *only* as the criteria family `Λ = Ψ` for the Λ-convexity framework
(`IsLambdaConvex`, `L04-D10`). That framework represents **each criteria-family
member by its strict part `▷`** — the only thing the Λ-convexity inclusion
`{x | x ≻ y} ⊆ {x | x ▷ y}` ever consults — an encoding audited FAITHFUL for
`L04-D10`/`L04-D11` and already applied in `L04-C6` (the book's weak family
`{⊵_L, ⊵_R}` stored as the strict `{(· > ·), (· < ·)}`). Consistently, `Ψ` collects
the **strict parts** `>_v = ` (`algLinearStrictOrder v`). This is also what the
book's *own* Ψ-convexity condition consults: its proof produces `≥_v ∈ Ψ` such that
"`x >_v y` for every `x ∈ U(y)`" — the **strict** `>_v`. Storing the weak `≥_v`
instead would make `IsLambdaConvex w Ψ` a *strictly weaker*, different predicate
(the inclusion into `{x | v·x ≥ v·y}` admits level-set points the book's
`{x | v·x > v·y}` excludes), i.e. a subtle unfaithfulness — hence strict.

`>_v` (`v·x > v·y`) is exactly the strict (asymmetric) part of `≥_v`
(`v·x > v·y ↔ (v·x ≥ v·y ∧ ¬ v·y ≥ v·x)`), so collecting strict parts loses nothing
the framework consults — the same faithfulness reasoning `L04-D10` records. The
book's weak `≥_v` is still rendered in full as `algLinearOrder`, the Definition's
primary named object; `>_v` is its strict part.

### Carrier

The orderings live on the commodity space `X = ℝ^K₊ = ↥(nonnegOrthant K)`
(`L04-D1`, reused unchanged). `K : ℕ` is left a free datum (no `K ≥ 1`), matching
the sibling L04 definitions; at `K = 0` there is no nonzero `v`, so `Ψ` is empty —
a faithful degenerate reading, not a defect.
-/

/-- (Internal modeling helper, not a registered book item — the Euclidean inner
product used to state the algebraic linear orderings; unregistered, per CLAUDE.md
§2.8, like `convexCombination`.) The **value** `v·x = Σ_k v_k x_k` of a bundle `x`
under the value vector `v`: the standard Euclidean inner product on `ℝ^K`, written as
the explicit finite sum (not `Matrix.dotProduct` / `EuclideanSpace.inner`) — see the
section docstring. -/
def linearValue (v : Fin K → ℝ) (x : ↥(nonnegOrthant K)) : ℝ := ∑ k, v k * x.val k

/-- The **algebraic linear ordering** `≥_v` (Lecture 4, printed p. 56, PDF p. 66).
For a nonzero value vector `v`, `x ≥_v y` iff `v·x ≥ v·y`: bundles are scored by the
Euclidean value `v·x` (`linearValue`) and ranked by that scalar. This is the book's
**weak** ordering — reflexive, transitive, and complete (total) but **not**
antisymmetric (distinct bundles on a level set `v·x = c` are `≥_v`-equivalent), i.e.
a *complete preorder*, the book's "linear ordering" read loosely (see the section
docstring; do not over-model as antisymmetric). Its strict part is
`algLinearStrictOrder v` (`>_v`), which is what the family `Ψ` collects. -/
def algLinearOrder (v : Fin K → ℝ) : ↥(nonnegOrthant K) → ↥(nonnegOrthant K) → Prop :=
  fun x y => linearValue v y ≤ linearValue v x

/-- The **strict algebraic linear ordering** `>_v`: `x >_v y` iff `v·x > v·y`. This is
the **strict (asymmetric) part** of `≥_v` (`algLinearOrder v`) — indeed
`v·x > v·y ↔ (v·x ≥ v·y ∧ ¬ v·y ≥ v·x)`. The book writes it `>_v` and uses it (only)
in the Ψ-convexity Claim's critical-ordering condition ("`x >_v y` for every
`x ∈ U(y)`"); it is the strict part `▷` that the Λ-convexity framework consults, so
it is the relation the family `Ψ` stores (see the section docstring for this design
call). Not itself a separate book Definition — the strict part of `≥_v`, rendered
directly as `v·x > v·y` to match the book's `>_v` notation. -/
def algLinearStrictOrder (v : Fin K → ℝ) : ↥(nonnegOrthant K) → ↥(nonnegOrthant K) → Prop :=
  fun x y => linearValue v y < linearValue v x

/-- The family **`Ψ`** of all algebraic linear orderings (Lecture 4, printed p. 56,
PDF p. 66): the book's `Ψ = { ≥_v : v ≠ 0 }`. Its members are stored as the **strict
parts** `>_v` (`algLinearStrictOrder v`) — the Λ-convexity framework's
members-are-strict-parts convention (`L04-D10`), which also matches the book's own
Ψ-convexity condition (consulting `>_v`); see the section docstring for this design
call. Rendered as the `Set` of relations `{ r | ∃ v ≠ 0, r = >_v }` on the commodity
space, the concrete `Λ = Ψ` the downstream Ψ-convexity Claim feeds to
`IsLambdaConvex`. Only `v ≠ 0` is required — no nonnegativity on `v` (negatives are
essential). At `K = 0` no nonzero `v` exists, so `Ψ = ∅` (a faithful degenerate
reading). -/
def Psi (K : ℕ) : Set (↥(nonnegOrthant K) → ↥(nonnegOrthant K) → Prop) :=
  { r | ∃ v : Fin K → ℝ, v ≠ 0 ∧ r = algLinearStrictOrder v }

end Rubinstein.Lecture04
