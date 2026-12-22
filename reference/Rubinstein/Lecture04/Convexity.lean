/-
Lecture 4 — Consumer Preferences: convexity of a preference relation.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the *Convexity* subsection of Lecture 4 (printed p. 52,
PDF p. 62). The book gives **three** definitions of convexity of a preference
relation `≿` on the commodity space `X = ℝ^K₊` and then proves them equivalent.
This file gathers that concept cluster; it begins with the shared
convex-combination operation on bundles and the **first** definition:

> **Convexity 1:** The preference relation `≿` satisfies convexity 1 if `x ≿ y`
> and `α ∈ (0, 1)` implies that `αx + (1 − α)y ≿ y` (fig. 4.2).

Both occurrences of the relation are the **weak** `≿` (verified against the
rendered page — no strict `≻`, no `∼`).

This is a Lecture-4 concept file distinct from monotonicity and continuity (its
own book subsection), so it lives in its own file, reusing the commodity space
`nonnegOrthant` and the preference world (`WeakPreference`) defined earlier
(CLAUDE.md §2.3, §3.1 — grow on demand). It gathers the whole convexity concept
cluster: the shared convex-combination operation, the three convexity definitions
and their equivalence, strict convexity, and — closing the book's subsection "the
properties of the utility representations of convex preferences" — the
characterization that a represented preference is convex iff its utility is
quasi-concave (`L04-C3`). It imports `Rubinstein.Lecture04.Monotonicity` for the
commodity space `nonnegOrthant` (and transitively `WeakPreference`) and
`Rubinstein.Lecture02.Utility` for `Represents`; both dependencies run one way
(CLAUDE.md §3.3 — Lecture 4 on Lectures 1 and 2, no cycle).

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture04.Monotonicity` supplies
`nonnegOrthant` and `WeakPreference` together with the real-arithmetic lemmas
(`mul_nonneg`, `add_nonneg`, `sub_nonneg`) used to keep the convex combination in
the orthant; `Rubinstein.Lecture02.Utility` supplies `Represents` (the book's
"`u` represents `≿`", `L02-D1`), needed to state the convexity ⟺ quasi-concavity
characterization (`L04-C3`); `Mathlib.Data.List.TFAE` supplies `List.TFAE` for the
three-way convexity equivalence (`L04-C2`).
-/

import Rubinstein.Lecture04.Monotonicity
import Rubinstein.Lecture02.Utility
import Mathlib.Data.List.TFAE

namespace Rubinstein.Lecture04

open Rubinstein.Lecture01
open Rubinstein.Lecture02

/-!
## The convex combination of two bundles (shared vocabulary)

The three convexity definitions all speak of the **coordinatewise convex
combination** `α·x + (1 − α)·y` of two bundles `x, y ∈ X = ℝ^K₊` for a scalar
`α`. Its coordinate `k` is `α · xₖ + (1 − α) · yₖ`.

### Why a bespoke operation, and not a Mathlib `segment` / `•`

The commodity space is modeled as the **`Set`-subtype** `↥(nonnegOrthant K)` of
`Fin K → ℝ` (`L04-D1`). That subtype is **not** a module — it is not closed under
scalar multiplication by negatives — so Mathlib's module-level convex-combination
vocabulary (`segment`, `openSegment`, `a • x + b • y`) does not act on the carrier
directly; those operate on the ambient module `Fin K → ℝ`. We therefore form the
combination in the ambient space `Fin K → ℝ` and repackage it as a bundle, carrying
the membership proof. That proof is exactly the book's standing fact that the
orthant is **convex**: for `0 ≤ α ≤ 1` and `x, y` with nonnegative coordinates,
`α · xₖ + (1 − α) · yₖ ≥ 0`. This is a *consequence of the domain* (the extractor's
"[Fact, not a hypothesis]"), so it is discharged inside the operation, never surfaced
as a premise of any convexity definition.

`convexCombination` takes the coefficient bounds `0 ≤ α` and `α ≤ 1` as arguments
(the closed unit interval), which is exactly what orthant-membership needs; each
convexity definition below quantifies `α` over the **open** interval `(0, 1)` (the
book's `α ∈ (0, 1)`) and feeds the weakened bounds. It is an internal modeling
device — shared statement vocabulary for the convexity definitions — not itself a
book Definition, so it is unregistered in the ledger (CLAUDE.md §2.8).
-/

/-- The **coordinatewise convex combination** `α·x + (1 − α)·y` of two bundles
`x, y ∈ ℝ^K₊`, as a bundle. Coordinate `k` is `α · xₖ + (1 − α) · yₖ`. For a
coefficient `α` in the closed unit interval (`0 ≤ α`, `α ≤ 1`) this lands back in
the nonnegative orthant (the orthant is convex), and that membership is discharged
here — it is a consequence of the domain, not a hypothesis of the convexity
definitions that use this operation. Shared statement vocabulary for the three
convexity definitions; not itself a book Definition. -/
def convexCombination {K : ℕ} (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x y : ↥(nonnegOrthant K)) : ↥(nonnegOrthant K) :=
  ⟨fun k => α * x.val k + (1 - α) * y.val k, by
    intro k
    exact add_nonneg (mul_nonneg hα0 (x.property k))
      (mul_nonneg (sub_nonneg.mpr hα1) (y.property k))⟩

/-- Swapping the two bundles of a convex combination replaces the coefficient by its
complement: `α·x + (1 − α)·y = (1 − α)·y + (1 − (1 − α))·x`, i.e.
`convexCombination α x y = convexCombination (1 − α) y x`. Pure coordinatewise
algebra (`ring`), with the differing orthant-membership proofs irrelevant
(`Subtype.ext`). (Internal helper for the `IsConvex1 ⇒ IsConvex2` leg of the
convexity equivalence, not a book item.) -/
lemma convexCombination_swap {K : ℕ} (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ 1 - α) (hβ1 : 1 - α ≤ 1) (x y : ↥(nonnegOrthant K)) :
    convexCombination α hα0 hα1 x y = convexCombination (1 - α) hβ0 hβ1 y x := by
  apply Subtype.ext
  funext k
  simp only [convexCombination]
  ring

/-!
## Convexity 1 (Lecture 4, printed p. 52, Definition)

The book (printed p. 52, the "Convexity" subsection, first of three definitions):

> **Convexity 1:** The preference relation `≿` satisfies convexity 1 if `x ≿ y` and
> `α ∈ (0, 1)` implies that `αx + (1 − α)y ≿ y`.

This is a **property of a preference relation** (a predicate on `≿`), not a claim to
be proven. Its logical shape is a **single one-way implication** universally
quantified over all bundles `x, y` and all `α ∈ (0, 1)`: from `x ≿ y` it concludes
`αx + (1 − α)y ≿ y`. There is **no** converse claim.

### Encoding

* `≿` is the book's preference relation on `X`, modeled by `WeakPreference
  ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive, complete on
  distinct pairs, transitive — the standing "preference relation" assumption, borne
  by the *type* of the input, not an extra hypothesis of this definition). Convexity 1
  references only the weak `≿` (`w.rel`), so completeness/transitivity are
  carried-but-unused.
* `x ≿ y` and the conclusion `αx + (1 − α)y ≿ y` are **both** the weak relation
  `w.rel` (verified `≿`, not `≻`, against the rendered page).
* `αx + (1 − α)y` is `convexCombination α hα0.le hα1.le x y`, the coordinatewise
  convex combination as a bundle (§ above); the orthant-membership it needs is
  discharged inside `convexCombination`, not added here.
* `α ∈ (0, 1)` is rendered by the two strict bounds `0 < α` and `α < 1` (the open
  unit interval), matching the `L04-D3`/`L04-D4` style of writing interval membership
  as explicit inequalities; their `.le` weakenings feed `convexCombination`.

`K : ℕ` is left a free datum (no `K ≥ 1`): a definition has no conclusion to weaken,
so staying `K`-general is the faithful choice, matching `L04-D1`–`L04-D4`.
-/

/-- **Convexity 1** (Lecture 4, printed p. 52, Definition). A preference relation
`w` (`≿`) on the commodity space `X = ℝ^K₊` **satisfies convexity 1** iff, for all
bundles `x, y` and all `α ∈ (0, 1)`,

* `x ≿ y → αx + (1 − α)y ≿ y`,

where `αx + (1 − α)y` is the coordinatewise convex combination `convexCombination`.
A single one-way implication (no converse); both relations are the weak `≿`
(`w.rel`). See the section docstring and ledger `L04-D5` for the encoding — in
particular why `α ∈ (0, 1)` is the two strict bounds and why the orthant-membership
of the combination is discharged inside `convexCombination`, not a premise here. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsConvex1 {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) : Prop :=
  ∀ (x y : ↥(nonnegOrthant K)) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1),
    w.rel x y → w.rel (convexCombination α hα0.le hα1.le x y) y

/-!
## Convexity 2 (Lecture 4, printed p. 52, Definition)

The book (printed p. 52, the "Convexity" subsection, second of three definitions):

> **Convexity 2:** The preference relation `≿` satisfies convexity 2 if for all
> `x, y`, and `z` such that `z = αx + (1 − α)y` for some `α ∈ (0, 1)`, `z ≿ x` or
> `z ≿ y`.

This is a **property of a preference relation** (a predicate on `≿`), not a claim to
be proven. Its logical shape is a **single one-way implication** universally
quantified over **three** bundles `x, y, z`: from the hypothesis that `z` is a strict
interior convex combination of `x` and `y` (`z = αx + (1 − α)y` for **some**
`α ∈ (0, 1)`) it concludes the disjunction `z ≿ x ∨ z ≿ y`. Both disjuncts are the
**weak** `≿` (verified `≿`, not `≻`, against the rendered page). There is **no**
converse claim.

### Encoding

* `≿` is the book's preference relation on `X`, modeled by `WeakPreference
  ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive, complete on
  distinct pairs, transitive — the standing "preference relation" assumption, borne
  by the *type* of the input, not an extra hypothesis of this definition). Convexity 2
  references only the weak `≿` (`w.rel`), so completeness/transitivity are
  carried-but-unused.
* `x, y, z` are **three** universally-quantified bundles. `z` is a genuine bound
  variable (not eliminated), matching the book's "for all `x, y`, and `z` such that
  …": the combination sits in the **hypothesis** (constraining `z`), not in the
  conclusion — the distinguishing shape of Convexity 2 versus Convexity 1 (where the
  combination is built in the conclusion `αx + (1 − α)y ≿ y`).
* "`z = αx + (1 − α)y` for **some** `α ∈ (0, 1)`" is the **existential hypothesis**
  `∃ (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1), z = convexCombination α hα0.le hα1.le x y`:
  the book's "for some `α`" is a literal `∃`; `α ∈ (0, 1)` is the two strict bounds
  `0 < α`, `α < 1` (open interval, endpoints excluded, matching `L04-D5`); and
  `αx + (1 − α)y` is the shared `convexCombination` helper (§ "The convex combination
  of two bundles"), the `.le` weakenings of `hα0`, `hα1` feeding its coefficient
  bounds. Equating the *given* bundle `z` to `convexCombination …` is subtype equality
  (componentwise on `.val`, `Subtype.ext_iff`), so the orthant-membership proofs are
  irrelevant to it — `z`'s own membership is carried by its type, so no closure side
  condition is surfaced.
* The conclusion `z ≿ x ∨ z ≿ y` is `w.rel z x ∨ w.rel z y` (inclusive disjunction,
  both the **weak** `w.rel`).

The literal existential-in-hypothesis form transcribed here is logically **equivalent**
to the per-`α` universal form
`∀ x y, ∀ α ∈ (0, 1), (αx + (1 − α)y ≿ x) ∨ (αx + (1 − α)y ≿ y)` — the conclusion is
`α`-independent, so `(∃ α, P α) → Q ↔ ∀ α, (P α → Q)` (`exists_imp`). We keep the
book's literal "for all `x, y, z` … for some `α`" shape (the extractor's quantifier
flag, resolved at gate (a)).

`K : ℕ` is left a free datum (no `K ≥ 1`): a definition has no conclusion to weaken,
so staying `K`-general is the faithful choice, matching `L04-D1`–`L04-D5`.
-/

/-- **Convexity 2** (Lecture 4, printed p. 52, Definition). A preference relation
`w` (`≿`) on the commodity space `X = ℝ^K₊` **satisfies convexity 2** iff, for all
bundles `x, y, z`,

* if `z = αx + (1 − α)y` for some `α ∈ (0, 1)`, then `z ≿ x ∨ z ≿ y`,

where `αx + (1 − α)y` is the coordinatewise convex combination `convexCombination`
and both disjuncts are the weak `≿` (`w.rel`). A single one-way implication (no
converse) universally quantified over three bundles, with the convex combination in
the **hypothesis** (constraining `z`) — the shape distinguishing Convexity 2 from
Convexity 1. See the section docstring and ledger `L04-D6` for the encoding — in
particular why "for some `α`" is a literal `∃`, why `α ∈ (0, 1)` is the two strict
bounds, and that this literal form is equivalent to the per-`α` universal form. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsConvex2 {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) : Prop :=
  ∀ (x y z : ↥(nonnegOrthant K)),
    (∃ (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1),
        z = convexCombination α hα0.le hα1.le x y) →
    (w.rel z x ∨ w.rel z y)

/-!
## Convexity 3 (Lecture 4, printed p. 52, Definition)

The book (printed p. 52, the "Convexity" subsection, third of three definitions)
first **recalls the notion of a convex set** and then defines convexity 3 in terms
of it:

> (Recall that a set `A` is convex if `λa + (1 − λ)b ∈ A` for all `a, b ∈ A` and all
> `λ ∈ (0, 1)`.)
>
> **Convexity 3:** The preference relation `≿` satisfies convexity 3 if for all `y`
> the set `AsGoodAs(y) = {z ∈ X | z ≿ y}` is convex (fig. 4.2).

This is a **property of a preference relation** (a predicate on `≿`), not a claim to
be proven. Its logical shape: universally over the reference bundle `y`, the **upper
contour set** `AsGoodAs(y)` — the "at least as good as `y`" set — is convex. Both
occurrences of the relation are the **weak** `≿` (verified `≿`, not `≻`, against the
rendered page).

### Encoding — "AsGoodAs(y) is convex" is unfolded against the book's own convex-set
definition

The book gives convexity 3 as "for all `y`, the set `AsGoodAs(y)` is convex", where
"convex" is the recalled ambient notion "`λa + (1 − λ)b ∈ A` for all `a, b ∈ A`,
`λ ∈ (0, 1)`". We render this by **substituting `AsGoodAs(y)` for `A` and unfolding
that convex-set definition**, which is exactly the book's own reading:

* `a, b ∈ AsGoodAs(y)` unfolds to the two membership premises `a ≿ y` and `b ≿ y`
  (membership in `{z ∈ X | z ≿ y}` beyond being a bundle is precisely `≿ y`);
* `λa + (1 − λ)b ∈ AsGoodAs(y)` unfolds to `λa + (1 − λ)b ≿ y` (its `∈ X` half is
  automatic — orthant convexity — and is discharged inside `convexCombination`, not
  surfaced as a premise);

giving the single one-way implication `∀ y a b, ∀ α ∈ (0, 1), a ≿ y → b ≿ y →
αa + (1 − α)b ≿ y`. We do **not** wrap this in a separate `AsGoodAs`/`IsConvexSet`
helper: the commodity space is the **`Set`-subtype** `↥(nonnegOrthant K)`, which is
**not** a module, so Mathlib's set-convexity (`Convex`, `segment`) does not act on
the carrier at all (the same reason `convexCombination` exists — see § "The convex
combination of two bundles"); a bespoke `IsConvexSet` predicate would only re-wrap
this identical unfolded form. So we transcribe the unfolded implication directly,
matching how Convexity 1 (`L04-D5`) and Convexity 2 (`L04-D6`) already use
`convexCombination`.

* `αa + (1 − α)b` is `convexCombination α hα0.le hα1.le a b` (coordinatewise
  `k ↦ α·aₖ + (1 − α)·bₖ` as a bundle); the orthant-membership it needs is discharged
  inside `convexCombination`, not added here.
* `α ∈ (0, 1)` is the two strict bounds `0 < α`, `α < 1` (open unit interval),
  matching `L04-D5`/`L04-D6`; the `.le` weakenings feed `convexCombination`.

**Printed text (flagged, resolved at gate (a)).** The printed convex-set definition
literally reads "`vλa + (1 − λ)b ∈ A`" — a stray leading "`v`", verified in the
printed text, not a `pdftotext` artifact. We read the intended term as
`λa + (1 − λ)b`, and we render it so. The book writes the scalar `λ` here (vs `α`
in Convexity 1/2); `λ` is a Lean keyword, so we use `α`, a mere renaming.

`K : ℕ` is left a free datum (no `K ≥ 1`): a definition has no conclusion to weaken,
so staying `K`-general is the faithful choice, matching `L04-D1`–`L04-D6`.
-/

/-- **Convexity 3** (Lecture 4, printed p. 52, Definition). A preference relation
`w` (`≿`) on the commodity space `X = ℝ^K₊` **satisfies convexity 3** iff, for every
reference bundle `y`, the **upper contour set** `AsGoodAs(y) = {z ∈ X | z ≿ y}` is a
convex set — i.e., for all bundles `a, b` and all `α ∈ (0, 1)`,

* `a ≿ y → b ≿ y → αa + (1 − α)b ≿ y`,

where `αa + (1 − α)b` is the coordinatewise convex combination `convexCombination`
and all three relations are the weak `≿` (`w.rel`). This is the book's convex-set
definition (`λa + (1 − λ)b ∈ A` for `a, b ∈ A`, `λ ∈ (0, 1)`) unfolded with
`A = AsGoodAs(y)`. See the section docstring and ledger `L04-D7` for the encoding —
in particular why the set-convexity is unfolded directly (the carrier is not a
module, so no Mathlib `Convex`), why `α ∈ (0, 1)` is the two strict bounds, that the
combination's orthant-membership is discharged inside `convexCombination` (not a
premise), and the printed `vλa` read as `λa`. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsConvex3 {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) : Prop :=
  ∀ (y a b : ↥(nonnegOrthant K)) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1),
    w.rel a y → w.rel b y → w.rel (convexCombination α hα0.le hα1.le a b) y

/-!
## The three convexity definitions are equivalent (Lecture 4, printed p. 53, Claim)

The book (printed p. 53, PDF p. 63, the `Claim:` immediately following the three
convexity definitions):

> **Claim:** The three definitions of convexity are equivalent.

Fix **one** preference relation `≿` on `X = ℝ^K₊`. The Claim asserts that, for that
same relation, the three convexity properties `IsConvex1`, `IsConvex2`, `IsConvex3`
are mutually equivalent: if `≿` satisfies any one of them it satisfies the other two.
This is a **Claim to be proven** (unlike the three predicates it relates, which are
Definitions). The Claim adds no new quantified variable — it equates the three
predicates of the single fixed `≿`. The book proves it by the implication cycle
`Convexity 1 ⇒ Convexity 2 ⇒ Convexity 3 ⇒ Convexity 1`, whence by transitivity of
implication all three are pairwise equivalent (proof context, not the statement).

### Encoding — a `List.TFAE` of the three predicates

* `≿` is the book's preference relation on `X`, the **single fixed input**
  `w : WeakPreference ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive,
  complete on distinct pairs, transitive — the standing "preference relation"
  assumption, borne by the *type* of the input, not extra hypotheses). Unlike the three
  Definitions, whose bodies reference only the weak `≿`, this Claim's **proof** genuinely
  uses all three preference laws — reflexivity (in `Convexity 3 ⇒ 1`), completeness (in
  `1 ⇒ 2`), transitivity (in `2 ⇒ 3`) — so all three are load-bearing here, though they
  remain carried by `w`'s type, not surfaced as premises.
* "the three properties are equivalent" is rendered by Mathlib's **`List.TFAE`** ("the
  following are equivalent") on the three-element list `[w.IsConvex1, w.IsConvex2,
  w.IsConvex3]`. `List.TFAE l` unfolds to `∀ p ∈ l, ∀ q ∈ l, p ↔ q` — i.e. all listed
  propositions are pairwise biconditional — which is exactly the book's full three-way
  (mutual) equivalence. This is the idiomatic Mathlib vocabulary for an "are equivalent"
  claim, it matches the book's cycle-of-implications proof shape (`tfae_have 1 → 2`, …),
  and any single direction is recovered downstream via `TFAE.out`. A hand-written
  conjunction of iffs `(IsConvex1 ↔ IsConvex2) ∧ (IsConvex2 ↔ IsConvex3)` is logically
  equivalent; `List.TFAE` is preferred as the standard, reusable form.

`K : ℕ` is left a free datum (no `K ≥ 1`), matching the three Definitions
(`L04-D5`–`L04-D7`) and the standing setup; the equivalence holds `K`-generally. No
hypothesis beyond `w` — in particular **no** monotonicity, strong monotonicity, or
continuity (the extractor's "must not add"). See the ledger `L04-C2` for the
per-hypothesis faithfulness table.
-/

/-- **Convexity — the three definitions are equivalent** (Lecture 4, printed p. 53,
Claim). For a **single fixed** preference relation `w` (`≿`) on the commodity space
`X = ℝ^K₊`, the three convexity properties are mutually equivalent:

* `List.TFAE [w.IsConvex1, w.IsConvex2, w.IsConvex3]`,

i.e. each of `IsConvex1`, `IsConvex2`, `IsConvex3` holds iff the others do (`List.TFAE`
= all listed propositions pairwise biconditional). This is the book's full three-way
equivalence of its three convexity definitions; the book proves it by the implication
cycle `1 ⇒ 2 ⇒ 3 ⇒ 1`, whose three legs use reflexivity, completeness, and transitivity
of `≿` respectively (all carried by `w`'s type, `L01-D2`). No hypothesis beyond `w`:
`K` is free (no `K ≥ 1`) and no monotonicity/continuity is assumed. See the section
docstring and ledger `L04-C2` for the encoding — in particular why `List.TFAE` is the
chosen rendering of "the three are equivalent". -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.isConvex_tfae {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) :
    [w.IsConvex1, w.IsConvex2, w.IsConvex3].TFAE := by
  -- Total comparability of any two bundles: reflexivity on the diagonal,
  -- completeness off it (the only place the preference laws enter besides
  -- transitivity in `2 ⇒ 3` and reflexivity in `3 ⇒ 1`).
  have hcompare : ∀ x y : ↥(nonnegOrthant K), w.rel x y ∨ w.rel y x := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; exact Or.inl (w.refl x)
    · exact w.complete x y hxy
  -- Convexity 1 ⇒ Convexity 2 (completeness of `≿`, and the coefficient swap).
  have h12 : w.IsConvex1 → w.IsConvex2 := by
    intro h1 x y z hz
    obtain ⟨α, hα0, hα1, hzeq⟩ := hz
    rcases hcompare x y with hxy | hyx
    · -- `x ≿ y`: the combination `≿ y`, and `z` is that combination, so `z ≿ y`.
      right
      rw [hzeq]
      exact h1 x y α hα0 hα1 hxy
    · -- `y ≿ x`: the `(1 − α)`-combination of `y, x` is `≿ x`; swap it back to `z`.
      left
      have h0' : (0 : ℝ) < 1 - α := by linarith
      have h1' : (1 : ℝ) - α < 1 := by linarith
      have key := h1 y x (1 - α) h0' h1' hyx
      rw [← convexCombination_swap α hα0.le hα1.le h0'.le h1'.le x y] at key
      rw [hzeq]
      exact key
  -- Convexity 2 ⇒ Convexity 3 (transitivity of `≿`).
  have h23 : w.IsConvex2 → w.IsConvex3 := by
    intro h2 y a b α hα0 hα1 hay hby
    rcases h2 a b (convexCombination α hα0.le hα1.le a b) ⟨α, hα0, hα1, rfl⟩ with hza | hzb
    · exact w.trans _ a y hza hay
    · exact w.trans _ b y hzb hby
  -- Convexity 3 ⇒ Convexity 1 (reflexivity of `≿`, via `y ≿ y`).
  have h31 : w.IsConvex3 → w.IsConvex1 := by
    intro h3 x y α hα0 hα1 hxy
    exact h3 y x y α hα0 hα1 hxy (w.refl y)
  -- Assemble the implication cycle `1 ⇒ 2 ⇒ 3 ⇒ 1` into the three-way equivalence.
  refine List.tfae_of_cycle ?_ ?_
  · exact List.IsChain.cons_cons h12 (List.IsChain.cons_cons h23 (List.IsChain.singleton _))
  · exact h31

/-!
## Strict convexity (Lecture 4, printed p. 53, Definition)

The book (printed p. 53, PDF p. 63), introduced right after the three-way convexity
equivalence Claim with "Convexity also has a stronger version:":

> **Strict Convexity:** The preference relation `≿` satisfies strict convexity if
> `a ≿ y`, `b ≿ y`, `a ≠ b`, and `λ ∈ (0, 1)` imply that `λa + (1 − λ)b ≻ y`.

This is a **property of a preference relation** (a predicate on `≿`), not a claim to
be proven. Its logical shape is a **single one-way implication** universally
quantified over all bundles `a, b, y` and all `λ ∈ (0, 1)`: from three antecedents —
`a ≿ y` (weak), `b ≿ y` (weak), and `a ≠ b` — it concludes `λa + (1 − λ)b ≻ y`
(**strict**). There is **no** converse claim.

### The weak-hypothesis / strict-conclusion asymmetry is the whole content

What makes this the *stronger* version of convexity (`IsConvex3`, `L04-D7`) is the
relation directions: the two membership hypotheses `a ≿ y`, `b ≿ y` are the **weak**
`≿` (`w.rel`), but the conclusion `λa + (1 − λ)b ≻ y` is the **strict** `≻`
(`w.Strict`, `L01`), and there is the extra distinctness hypothesis `a ≠ b`. Strict
convexity is precisely `IsConvex3` with (i) the conclusion strengthened from `≿` to
`≻` and (ii) the added antecedent `a ≠ b`. Neither relation may be collapsed
(verified `≿` weak / `≻` strict against the rendered page — the text extractor drops
the strict glyph, as it does elsewhere on this page; the weak `≿` renders as `%`, so
the conclusion's dropped glyph is the strict `≻`, not `≿`).

### Encoding

* `≿` is the book's preference relation on `X`, modeled by `WeakPreference
  ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive, complete on
  distinct pairs, transitive), borne by the input's *type*, not an extra hypothesis.
* `a ≿ y` and `b ≿ y` are the **weak** `w.rel`; the conclusion `λa + (1 − λ)b ≻ y`
  is the induced **strict** `w.Strict` (`= w.rel _ y ∧ ¬ w.rel y _`, `L01`).
* `a ≠ b` is **bundle inequality** on the carrier `↥(nonnegOrthant K)` (subtype
  inequality — componentwise on `.val`, so exactly "the bundles differ in ≥1
  coordinate", the book's vector `a ≠ b`, not a `≻`/`∼` negation), matching the
  `x ≠ y` treatment in strong monotonicity (`L04-D2`). **Only** `a ≠ b` is required —
  **not** `a ≠ y` or `b ≠ y`: the book permits `a = y` or `b = y`.
* `λa + (1 − λ)b` is `convexCombination α hα0.le hα1.le a b`, the shared
  coordinatewise convex-combination helper (§ "The convex combination of two
  bundles"); the orthant-membership it needs is discharged inside `convexCombination`,
  not surfaced as a premise.
* `λ ∈ (0, 1)` is the two strict bounds `0 < α`, `α < 1` (open unit interval,
  endpoints excluded; the book's scalar `λ` renamed `α` — a Lean keyword clash),
  matching `L04-D5`–`L04-D7`; the `.le` weakenings feed `convexCombination`.

`K : ℕ` is left a free datum (no `K ≥ 1`): a definition has no conclusion to weaken,
so staying `K`-general is the faithful choice, matching `L04-D1`–`L04-D7`.
-/

/-- **Strict convexity** (Lecture 4, printed p. 53, Definition). A preference
relation `w` (`≿`) on the commodity space `X = ℝ^K₊` **satisfies strict convexity**
iff, for all bundles `a, b, y` and all `λ ∈ (0, 1)`,

* `a ≿ y → b ≿ y → a ≠ b → λa + (1 − λ)b ≻ y`,

where `λa + (1 − λ)b` is the coordinatewise convex combination `convexCombination`,
the two membership hypotheses are the **weak** `≿` (`w.rel`) and the conclusion is the
induced **strict** `≻` (`w.Strict`, `L01`). This is the "stronger version" of
convexity: exactly `IsConvex3` (`L04-D7`) with the conclusion strengthened from `≿`
to `≻` and the added distinctness antecedent `a ≠ b` (only `a ≠ b` — not `a ≠ y` or
`b ≠ y`). See the section docstring and ledger `L04-D8` for the encoding — in
particular the load-bearing weak-hypothesis / strict-conclusion asymmetry, that
`a ≠ b` is bundle inequality, why `λ ∈ (0, 1)` is the two strict bounds, and that the
combination's orthant-membership is discharged inside `convexCombination`, not a
premise here. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsStrictlyConvex {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) : Prop :=
  ∀ (a b y : ↥(nonnegOrthant K)) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1),
    w.rel a y → w.rel b y → a ≠ b →
      w.Strict (convexCombination α hα0.le hα1.le a b) y

/-!
## Convexity of a preference ⟺ quasi-concavity of its utility (Lecture 4, printed p. 53, Claim)

The book (printed p. 53, PDF p. 63), in the paragraph "We now look at the properties
of the utility representations of convex preferences", first recalls quasi-concavity
in a reminder box and then states the characterization:

> Recall that a function `u` is *concave* if for all `x, y`, and `λ ∈ [0, 1]` we have
> `u(λx + (1 − λ)y) ≥ λu(x) + (1 − λ)u(y)`, and it is **quasi-concave if for all `y`
> the set `{x | u(x) ≥ u(y)}` is convex**. …
>
> **Claim (A).** If a preference relation is represented by a utility function, then
> it is **convex iff the utility function is quasi-concave**.

This is a **Claim to be proven** (a genuine biconditional), universal over `≿` and any
representing `u`. The passage continues with two further, *separate* assertions — (B)
that convexity of `≿` does not force a *concave* representing `u`, and (C) that
continuous convex preferences may have no concave representation at all (the `ℝ`
counterexample, item `L04-C4`); those are counterexample-driven negatives inseparable
from that witness and are **not** part of this item. The `L04-C3` target is assertion
(A) alone.

### Why (A) is a short, clean library theorem

Under a representing `u` (`Represents w u` = `∀ x y, x ≿ y ↔ u x ≥ u y`, `L02-D1`),
the book's upper contour set `{x | u(x) ≥ u(y)}` is **literally** the preference's
`AsGoodAs(y) = {x | x ≿ y}`. So "`u` quasi-concave" (all those sets convex) and
"convexity 3 of `≿`" (`IsConvex3`, `L04-D7`: all `AsGoodAs(y)` convex) are the *same*
condition after rewriting `≿` to `≥` through `Represents`. The full "`≿` is convex"
is then reached from convexity 3 by the three-way equivalence `L04-C2`
(`isConvex_tfae`).

### Encoding — "`u` quasi-concave" as the book's own upper-contour form

We render "`u` is quasi-concave" **verbatim from the book**: "for all `y` the set
`{x | u(x) ≥ u(y)}` is convex", with the recalled convex-set notion (`λa + (1 − λ)b ∈
A` for all `a, b ∈ A`, `λ ∈ (0, 1)`, p. 52) unfolded against `A = {x | u x ≥ u y}` —
exactly as `IsConvex3` (`L04-D7`) unfolds `AsGoodAs(y)`:

* `a, b ∈ {x | u x ≥ u y}` unfold to the two premises `u a ≥ u y` and `u b ≥ u y`;
* `λa + (1 − λ)b ∈ {x | u x ≥ u y}` unfolds to `u(λa + (1 − λ)b) ≥ u y` (its `∈ X`
  half is automatic — orthant convexity — discharged inside `convexCombination`, not
  a premise);

giving `IsQuasiconcaveOnOrthant u := ∀ y a b, ∀ α ∈ (0, 1), u a ≥ u y → u b ≥ u y →
u(αa + (1 − α)b) ≥ u y`. This is `IsConvex3`'s body with the weak preference `w.rel`
replaced by the utility comparison `≥` on `ℝ`.

**Not Mathlib `QuasiconcaveOn`.** Mathlib's `QuasiconcaveOn 𝕜 s f` needs the domain to
be a module with `SMul 𝕜 E` (its `a • x + b • y`), but the commodity space is the
**`Set`-subtype** `↥(nonnegOrthant K)`, which is **not** a module (not closed under
negative scaling) — the same reason `convexCombination` exists and `IsConvex1`–`3`
avoid Mathlib set-convexity. So we transcribe the book's upper-contour form directly
with the shared `convexCombination` helper, `α ∈ (0, 1)` the two strict bounds, matching
`L04-D5`–`L04-D7`. `IsQuasiconcaveOnOrthant` is internal statement-vocabulary for this
Claim (mirroring `IsContinuousOnOrthant` for `L04-C1`), not itself a book Definition, so
it is unregistered in the ledger (CLAUDE.md §2.8).

**The book's "for all `y`, thresholds `u(y)`" is the standard quasi-concavity.**
Quantifying `y` over the whole domain makes the thresholds `{u(y)}` cover every value
`u` attains; for `c` below/above the range the level set is all of / none of `X` (convex
trivially), so the book's family of level sets `{x | u x ≥ u y}` is faithful to the
usual "all thresholds `c`" quasi-concavity — they are equivalent, and equivalent in turn
to `u(αa + (1 − α)b) ≥ min(u a, u b)` (take `y` the worse of `a, b`).

### Encoding — "`≿` is convex" as `IsConvex1`, interchangeable via `L04-C2`

"`≿` is convex" is rendered by `IsConvex1` (`L04-D5`), the book's headline (first)
convexity definition. By the just-proven three-way equivalence `L04-C2`
(`isConvex_tfae`), `IsConvex1`, `IsConvex2`, `IsConvex3` are unconditionally
interchangeable for any `WeakPreference`, so naming any one is faithful to the book's
unqualified "convex"; `IsConvex1` is chosen as the headline notion (the proof routes
through the `IsConvex3` form that matches quasi-concavity, `L04-C2` bridging the two).

### Hypotheses — only the representation; no monotonicity, no continuity

The only inputs are the preference `w`, a function `u`, and the **representation**
`hrep : Represents w u` — the book's antecedent "represented by a utility function", a
genuine free input (the caller supplies `u` and the proof it represents `≿`), not a
laundered obligation. In particular **no** monotonicity, **no** continuity, and **no**
extra `ℝ^K₊` structure (order/module) on the carrier: (A) uses only that `X` is a convex
set. Completeness and transitivity of `w` are borne by the `WeakPreference` type
(`L01-D2`); under `Represents` they are automatic (inherited from `≥` on `ℝ`), never
surfaced as premises. `K : ℕ` is a free datum (no `K ≥ 1`), matching `L04-D1`–`L04-D8`.
-/

/-- **Quasi-concavity of a utility function on `ℝ^K₊`** (Lecture 4, printed p. 53,
reminder box). A real-valued function `u` on the commodity space `X = ℝ^K₊` is
*quasi-concave* iff, for every reference bundle `y`, the upper contour set
`{x | u x ≥ u y}` is a convex set — i.e., for all bundles `a, b` and all `α ∈ (0, 1)`,

* `u a ≥ u y → u b ≥ u y → u (αa + (1 − α)b) ≥ u y`,

where `αa + (1 − α)b` is the coordinatewise convex combination `convexCombination`.
This is the book's own definition of quasi-concavity ("for all `y` the set
`{x | u(x) ≥ u(y)}` is convex") with the recalled convex-set notion (`λa + (1 − λ)b ∈ A`
for `a, b ∈ A`, `λ ∈ (0, 1)`) unfolded against `A = {x | u x ≥ u y}` — exactly the shape
of `IsConvex3` (`L04-D7`) with the weak preference `≿` (`w.rel`) replaced by the utility
comparison `≥` on `ℝ`. Internal statement-vocabulary for the convexity ⟺ quasi-concavity
Claim (`L04-C3`), mirroring `IsContinuousOnOrthant` for `L04-C1`; not itself a book
Definition. See the section docstring and ledger `L04-C3` for the encoding — in
particular why the book's upper-contour form is transcribed directly (the carrier is not
a module, so no Mathlib `QuasiconcaveOn`), why `α ∈ (0, 1)` is the two strict bounds, and
that the combination's orthant-membership is discharged inside `convexCombination`, not a
premise. -/
def IsQuasiconcaveOnOrthant {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ) : Prop :=
  ∀ (y a b : ↥(nonnegOrthant K)) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1),
    u a ≥ u y → u b ≥ u y → u (convexCombination α hα0.le hα1.le a b) ≥ u y

/-- **Claim (A)** (Lecture 4, printed p. 53, PDF p. 63). If a utility function `u`
**represents** the preference relation `w` (`≿`) on the commodity space `X = ℝ^K₊`
(`Represents w u`, `L02-D1`: `∀ x y, x ≿ y ↔ u x ≥ u y`), then `≿` is convex iff `u` is
quasi-concave:

* `w.IsConvex1 ↔ IsQuasiconcaveOnOrthant u`.

"`≿` is convex" is rendered by `IsConvex1` (`L04-D5`), the book's headline convexity
definition; by the three-way equivalence `L04-C2` (`isConvex_tfae`) this is
unconditionally interchangeable with `IsConvex2`/`IsConvex3`, so the choice of
representative is immaterial to faithfulness. Under `Represents w u` the upper contour
set `{x | u x ≥ u y}` is literally `AsGoodAs(y) = {x | x ≿ y}`, so quasi-concavity of `u`
(`IsQuasiconcaveOnOrthant`) coincides with convexity 3 of `≿` (`IsConvex3`, `L04-D7`),
and `L04-C2` bridges convexity 3 to the headline `IsConvex1`.

The only hypotheses are `w`, `u`, and the representation `hrep` — the book's antecedent
"represented by a utility function", a genuine free input, not laundering. In particular
**no** monotonicity and **no** continuity (Claim (A) needs neither), and no extra `ℝ^K₊`
structure on the carrier; `K` is free (no `K ≥ 1`). Completeness and transitivity of `w`
are carried by the `WeakPreference` type (`L01-D2`) and are automatic under `Represents`.
See the section docstring and ledger `L04-C3` for the encoding. -/
theorem isConvex1_iff_quasiconcave_of_represents {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ)
    (hrep : Represents w u) :
    w.IsConvex1 ↔ IsQuasiconcaveOnOrthant u := by
  -- Step 2 (the mathematical content): bridge convexity 3 to quasi-concavity by
  -- rewriting each `≿` atom to a `≥` atom through the representation `hrep`.
  -- Under `Represents w u`, `AsGoodAs(y) = {x | x ≿ y}` is literally
  -- `{x | u x ≥ u y}`, so `IsConvex3 w` and `IsQuasiconcaveOnOrthant u` coincide.
  have bridge : w.IsConvex3 ↔ IsQuasiconcaveOnOrthant u := by
    constructor
    · intro h3 y a b α hα0 hα1 hay hby
      exact (hrep _ y).mp
        (h3 y a b α hα0 hα1 ((hrep a y).mpr hay) ((hrep b y).mpr hby))
    · intro hq y a b α hα0 hα1 hay hby
      exact (hrep _ y).mpr
        (hq y a b α hα0 hα1 ((hrep a y).mp hay) ((hrep b y).mp hby))
  -- Step 1 + 3: `IsConvex1 ↔ IsConvex3` from the three-way equivalence `L04-C2`,
  -- composed with the bridge.
  exact (w.isConvex_tfae.out 0 2).trans bridge

end Rubinstein.Lecture04
