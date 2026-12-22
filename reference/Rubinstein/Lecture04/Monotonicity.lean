/-
Lecture 4 — Consumer Preferences: the commodity space and monotonicity.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

Lecture 4 studies preferences on the **commodity space** `X = ℝ^K₊` (the standing
setup, printed p. 48). This file formalizes:

* the **commodity space** `X = ℝ^K₊` itself (`nonnegOrthant K`), the standing setup
  carried from printed p. 48;
* **Monotonicity** of a preference relation on the commodity space
  (`WeakPreference.IsMonotone`, printed p. 49, Definition);
* **Strong monotonicity** of a preference relation on the commodity space
  (`WeakPreference.IsStronglyMonotone`, printed p. 49, Definition);
* **Nonsatiation at a bundle** of a preference relation on the commodity space
  (`WeakPreference.IsNonsatiatedAt`, printed p. 49, Definition), the pointwise
  metric property introduced in the Examples of the same "Monotonicity" section.

This is the first Lecture-4 file; further Lecture-4 concepts (convexity,
continuity, …) are added as their own concept files reusing the commodity space
defined here (CLAUDE.md §2.3, §3.1 — grow on demand).

It imports Lecture 1's `WeakPreference` (Definition 2, the book's preference
relation `≿`) together with its induced strict preference `WeakPreference.Strict`
(`≻`); the dependency runs one way (CLAUDE.md §3.3).

Import narrowly (CLAUDE.md §3.4): add the specific `Mathlib.*` modules each item
needs — never a bare `import Mathlib`.
-/

import Rubinstein.Lecture01.Indifference
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Rubinstein.Lecture04

open Rubinstein.Lecture01

/-!
## The commodity space `X = ℝ^K₊` (Lecture 4 setup, printed p. 48)

The standing setup of Lecture 4 (printed p. 48) fixes a number of commodities `K`
and takes the choice set to be the **commodity space**

> `X = ℝ^K₊ = { x = (x₁, …, x_K) : xₖ ≥ 0 for all k }`,

the nonnegative orthant of `ℝ^K`. An element `x ∈ X` is a **bundle** and `xₖ` is
the quantity of commodity `k`.

### Encoding decision (the domain of the whole lecture — see ledger `L04-D1`)

We render `ℝ^K` as `Fin K → ℝ` (a bundle is a `K`-indexed tuple of reals; the
coordinate `xₖ` is `x.val k`), and the orthant `ℝ^K₊` as the **`Set`-subtype**
`{ x : Fin K → ℝ | ∀ k, 0 ≤ x k }` cut out by coordinatewise nonnegativity. This is
the most literal reading of the book's `{ x : xₖ ≥ 0 ∀k }` — the orthant *is* the
subset of `ℝ^K` of nonnegative-coordinate points — and it reuses the project's
existing idiom for a nonnegative region of a real coordinate space (Lecture 2's
`nonnegQuadrant : Set (ℝ × ℝ)`, the `K = 2` case).

`K : ℕ` is left a free datum: the book's "a commodity space" implies `K ≥ 1`, but a
*definition* has no conclusion to weaken, so we impose no `K ≥ 1` (the monotonicity
predicate below reads identically for every `K`, and staying `K`-general is the
faithful, minimal choice — the interesting content is `K ≥ 1`).
-/

/-- The **commodity space** `X = ℝ^K₊` (Lecture 4 setup, printed p. 48): the
nonnegative orthant of `ℝ^K`, i.e. the bundles `x = (x₁, …, x_K)` with `xₖ ≥ 0` for
every coordinate `k`. Rendered as the subtype of `Fin K → ℝ` (the coordinate `xₖ`
is `x.val k`) cut out by coordinatewise nonnegativity — see the section docstring
and ledger `L04-D1` for the encoding rationale. -/
def nonnegOrthant (K : ℕ) : Set (Fin K → ℝ) := { x | ∀ k, 0 ≤ x k }

/-!
## Monotonicity of a preference relation (Lecture 4, printed p. 49, Definition)

The book (printed p. 49, the first boxed definition of the "Monotonicity" section)
defines: a preference relation `≿` on the commodity space `X = ℝ^K₊` **satisfies
monotonicity** iff, for **all** bundles `x, y ∈ X`, both

1. **(weak part)** if `xₖ ≥ yₖ` for every coordinate `k`, then `x ≿ y`; and
2. **(strict part)** if `xₖ > yₖ` for every coordinate `k`, then `x ≻ y`.

This is a **property of a preference relation** (a predicate on `≿`), not a claim to
be proven: both clauses are constitutive requirements, joined by `∧`. The two are
**independent** and both load-bearing (drop neither): the weak part yields only
`x ≿ y` even under strict coordinatewise dominance, so it does not deliver the
`¬ (y ≿ x)` half of `x ≻ y`; the strict part has the narrower "strict in every
coordinate" antecedent.

### Encoding

* `≿` is the book's preference relation on `X`, modeled by `WeakPreference
  ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive, complete on
  distinct pairs, transitive — the standing "preference relation" assumption, borne
  by the *type* of the input, not an extra hypothesis of this definition).
* `x ≿ y` is `w.rel x y`; `x ≻ y` is the induced strict preference `w.Strict x y`
  (`L01`, `WeakPreference.Strict`: `w.rel x y ∧ ¬ w.rel y x`).
* "`xₖ ≥ yₖ` for all `k`" is `∀ k, x.val k ≥ y.val k` (weak coordinatewise
  dominance); "`xₖ > yₖ` for all `k`" is `∀ k, x.val k > y.val k` (strict in **every**
  coordinate). These are the explicit coordinatewise quantifiers, deliberately **not**
  the product-order `≤`/`<` on `Fin K → ℝ`: the product `<` is `≤`-everywhere-and-`≠`,
  which is *not* "strict in every coordinate" and would misstate clause 2.
-/

/-- **Monotonicity** (Lecture 4, printed p. 49, Definition). A preference relation
`w` (`≿`) on the commodity space `X = ℝ^K₊` **satisfies monotonicity** iff, for all
bundles `x, y ∈ X`:

* **(weak part)** `(∀ k, xₖ ≥ yₖ) → x ≿ y`, and
* **(strict part)** `(∀ k, xₖ > yₖ) → x ≻ y`,

where `x ≻ y` is the induced strict preference `WeakPreference.Strict`. The two
clauses are independent and both load-bearing; see the section docstring and ledger
`L04-D1` for the encoding (in particular why the strict part uses the explicit
coordinatewise `>`, not the product order, and why `x ≠ y` — belonging to *strong*
monotonicity — is absent here). -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsMonotone {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) : Prop :=
  (∀ x y : ↥(nonnegOrthant K), (∀ k, x.val k ≥ y.val k) → w.rel x y) ∧
  (∀ x y : ↥(nonnegOrthant K), (∀ k, x.val k > y.val k) → w.Strict x y)

/-!
## Strong monotonicity of a preference relation (Lecture 4, printed p. 49, Definition)

The book (printed p. 49, the definition given immediately after the plain-monotonicity
definition) defines: a preference relation `≿` on the commodity space `X = ℝ^K₊`
**satisfies strong monotonicity** iff, for **all** bundles `x, y ∈ X`,

> if `xₖ ≥ yₖ` for every coordinate `k` **and** `x ≠ y`, then `x ≻ y`.

This is a **property of a preference relation** (a predicate on `≿`), not a claim to be
proven. Its logical shape is a **single one-way implication**: weak coordinatewise
dominance together with distinctness implies the induced **strict** preference `x ≻ y`;
there is **no** converse claim.

### Encoding

* `≿` is the book's preference relation on `X`, modeled by `WeakPreference
  ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive, complete on
  distinct pairs, transitive — the standing "preference relation" assumption, borne by
  the *type* of the input, not an extra hypothesis of this definition).
* `x ≿ y` is `w.rel x y`; the conclusion `x ≻ y` is the induced strict preference
  `w.Strict x y` (`L01`, `WeakPreference.Strict`: `w.rel x y ∧ ¬ w.rel y x`) — the
  strict `≻`, verified against the rendered page, **not** the weak `≿`.
* "`xₖ ≥ yₖ` for all `k`" is `∀ k, x.val k ≥ y.val k` (weak coordinatewise dominance),
  the explicit coordinatewise quantifier.
* "`x ≠ y`" is bundle inequality `x ≠ y` on the carrier `↥(nonnegOrthant K)`. Because
  subtype equality is componentwise (`x = y ↔ x.val = y.val`), this is exactly "the
  bundles differ in at least one coordinate" — the book's vector `≠`, deliberately
  **not** encoded as a `≻`/`∼` negation. Together with weak dominance it forces at
  least one *strict* coordinate inequality, but **not** strictness in every coordinate.

-/

/-- **Strong monotonicity** (Lecture 4, printed p. 49, Definition). A preference
relation `w` (`≿`) on the commodity space `X = ℝ^K₊` **satisfies strong monotonicity**
iff, for all bundles `x, y ∈ X`,

* `(∀ k, xₖ ≥ yₖ) → x ≠ y → x ≻ y`,

where `x ≻ y` is the induced strict preference `WeakPreference.Strict`. A single
one-way implication (no converse): weak coordinatewise dominance together with bundle
distinctness `x ≠ y` implies strict preference. See the section docstring and ledger
`L04-D2` for the encoding — in particular why `x ≠ y` is bundle inequality
(equivalently, the bundles differ in at least one coordinate). -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsStronglyMonotone {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) : Prop :=
  ∀ x y : ↥(nonnegOrthant K), (∀ k, x.val k ≥ y.val k) → x ≠ y → w.Strict x y

/-!
## Nonsatiation at a bundle (Lecture 4, printed p. 49, Definition)

The book (printed p. 49, in the "Examples" of the "Monotonicity" section) defines,
for a fixed bundle `y ∈ X = ℝ^K₊`: a preference relation `≿` is **nonsatiated at the
bundle `y`** iff

> for any `ε > 0` there is some `x ∈ X` that is less than the distance `ε` away from
> `y`, so that `x ≻ y`.

This is a **pointwise** property (defined *at a given bundle `y`*, the parameter of the
definition), not a global one; it is a `Prop` predicate on the pair `(≿, y)`, not a
claim to be proven. Its logical shape is `∀ ε > 0, ∃ x ∈ X, d(x, y) < ε ∧ x ≻ y`: the
`ε` is universally quantified (outer), `x` is existential and may depend on `ε`.
Reading: arbitrarily close to `y` there is always a strictly-better bundle, so `y` is
never a local satiation point.

### Encoding

* `≿` is the book's preference relation on `X`, modeled by `WeakPreference
  ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive, complete on
  distinct pairs, transitive — the standing "preference relation" assumption, borne by
  the *type* of the input, not an extra hypothesis of this definition).
* `y : ↥(nonnegOrthant K)` is the bundle at which nonsatiation is asserted — the book's
  "*at the bundle `y`*", a genuine free parameter of the definition.
* `x ≻ y` is the induced strict preference `w.Strict x y` (`L01`,
  `WeakPreference.Strict`: `w.rel x y ∧ ¬ w.rel y x`) — the **strict** `≻` (the glyph
  dropped by the text extractor, verified `≻` against the rendered page), not the weak
  `≿`.
* `d(x, y) < ε` is `Real.sqrt (∑ k, (x.val k - y.val k) ^ 2) < ε`, the **standard
  Euclidean (L2) distance** on `ℝ^K`. The book fixes `d` as "the standard distance
  function" on `ℝ^K₊` in the very next section (Continuity, same page), and the
  Examples' own witness `u(x) = -√(Σ (xₖ - x*ₖ)²)` is written in exactly this L2 form —
  so `d` here is Euclidean (the extractor's `[INFERRED — metric]` flag, resolved to
  Euclidean at the human faithfulness gate).

  We write the Euclidean distance as the **explicit formula** `Real.sqrt (∑ (xₖ-yₖ)²)`
  rather than reaching for Mathlib's `EuclideanSpace.dist`: the bundle carrier is the
  subtype of `Fin K → ℝ`, whose ambient `dist` is the sup (L∞) metric, so obtaining the
  Euclidean `dist` would mean retyping every bundle through `WithLp 2` /
  `EuclideanSpace`, pulling in the inner-product-space stack and obscuring the formula.
  The explicit `Real.sqrt (∑ (xₖ-yₖ)²)` **is** that Euclidean distance written out
  (`EuclideanSpace.dist_eq`). Mathematically the choice of standard
  norm is immaterial here: on the finite-dimensional `ℝ^K` all norms are equivalent, so
  "every `ε`-ball around `y` meets `{x | x ≻ y}`" is the same predicate under the L1,
  L2, or L∞ metric; we use L2 to match the book's stated `d` literally.
* `x ≠ y` is **not** a premise: `x ≻ y` already forces `x ≠ y` by irreflexivity of `≻`
  (`WeakPreference.Strict.irrefl`), so it is a *consequence*, not an added hypothesis
  (the extractor's `[NOTED]` flag — do not bolt on a spurious `x ≠ y`).

`K : ℕ` is left a free datum (no `K ≥ 1`): a definition has no conclusion to weaken, so
staying `K`-general is the faithful choice, matching `L04-D1` / `L04-D2`.
-/

/-- **Nonsatiation at a bundle** (Lecture 4, printed p. 49, Definition). A preference
relation `w` (`≿`) on the commodity space `X = ℝ^K₊` is **nonsatiated at the bundle
`y`** iff

* `∀ ε > 0, ∃ x, d(x, y) < ε ∧ x ≻ y`,

where `d` is the standard Euclidean distance `d(x, y) = √(∑ₖ (xₖ - yₖ)²)` and `x ≻ y`
is the induced strict preference `WeakPreference.Strict`. Pointwise (at the fixed
bundle `y`): arbitrarily close to `y` there is always a strictly-better bundle. See the
section docstring and ledger `L04-D3` for the encoding — in particular why `d` is the
explicit Euclidean formula (not `EuclideanSpace.dist`), why the relation is the strict
`≻`, and why `x ≠ y` is a derived consequence rather than an added premise. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsNonsatiatedAt {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (y : ↥(nonnegOrthant K)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ x : ↥(nonnegOrthant K), Real.sqrt (∑ k, (x.val k - y.val k) ^ 2) < ε ∧ w.Strict x y

end Rubinstein.Lecture04
