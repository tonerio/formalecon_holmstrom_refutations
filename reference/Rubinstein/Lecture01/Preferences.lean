/-
Lecture 1 — Preferences.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes Lecture 1's concept of *preferences*. So far it contains:

* **page 3, Definition 1** — Rubinstein's "favorite" formalization of preferences
  as a *questionnaire answer function* `f` (the function-valued primitive);
* **page 6, Definition 2** — the *conventional* formalization of preferences as a
  binary "at least as good as" relation `≿` (`WeakPreference`);
* **pages 7–9** — the **equivalence of the two definitions**: the `Translation`
  one-to-one correspondence between Definition-1 and Definition-2 preferences
  (`Translation`, with its codomain-correctness, one-to-one, onto, and
  interpretation-preserving lemmas).

Further Lecture-1 items are added to this same concept file as they are formalized
(one concept — "a preference" — per file, CLAUDE.md §2.3).

Import narrowly (CLAUDE.md §3.4): add the specific `Mathlib.*` modules each item
needs — never a bare `import Mathlib`.
-/

import Rubinstein.Basic

namespace Rubinstein.Lecture01

/-!
## Definition 1 — preferences as a questionnaire-answer function

The book (Lecture 1, p. 3) defines *preferences on a set `X`* as a function `f`
that assigns, to every ordered pair `(x, y)` of **distinct** elements of `X`,
one of three symbolic answers:

* `x ≻ y` — "x is preferred to y",
* `y ≻ x` — "y is preferred to x",
* `I`     — "indifferent",

subject to, for any three *different* elements `x, y, z`, the following two
properties:

* **No order effect:** `f (x, y) = f (y, x)`.
* **Transitivity:**
  * if `f (x, y) = x ≻ y` and `f (y, z) = y ≻ z` then `f (x, z) = x ≻ z`, and
  * if `f (x, y) = I` and `f (y, z) = I` then `f (x, z) = I`.

The book stresses that `x ≻ y`, `y ≻ x`, and `I` are "merely symbols representing
verbal answers" — opaque output labels of `f`, **not** yet binary relations on `X`
and **not** `≻`/`∼` in any Mathlib order sense.

### Encoding decision (the central modeling choice — see ledger `L01-D1`)

The book's three "values" are *written* keyed to the pair `(x, y)` being asked
about (`x ≻ y`, `y ≻ x`, `I`). Read literally as labels keyed to the first/second
*slot* of the argument, the law `f (x, y) = f (y, x)` would compare slot-relative
verdicts with the arguments swapped, forcing a built-in flip into the equation —
the more error-prone reading, and not the one the book's prose requires.

The book's prose settles the intent: *"the answer to `Q(x, y)` must be identical
to the answer to `Q(y, x)`"* — the agent's verdict on the **unordered** pair is
order-independent. So we take the **semantic-winner** reading: an answer names
**which element wins, or indifference**, tied to the *named* elements (not to slot
order). We model the answer set by `PrefValue X`:

* `PrefValue.prefers a` — "the element `a` is the preferred one";
* `PrefValue.indiff`    — "indifferent".

With this codomain the book's law `f x y = f y x` is *literal equality* of the
named winner (no swap, no recoding), and it stays non-trivial — it says the **same
element** wins whichever way the question is presented. The three book symbols
become, for the question on `(x, y)`:

* `x ≻ y`  ≡  `f x y = PrefValue.prefers x`,
* `y ≻ x`  ≡  `f x y = PrefValue.prefers y`,
* `I`      ≡  `f x y = PrefValue.indiff`.

`PrefValue` is `X`-indexed and the winner could a priori be any element of `X`;
the requirement that the answer to `(x, y)` only ever names `x` or `y` is the
*legality* of the answer, recorded as a field (`legal`) of the structure below.

The Mathlib type `Ordering` (`lt`/`eq`/`gt`) is the *rejected* first/second-slot
encoding (it would force the flip above); Mathlib has no purpose-built type for
this opaque named-winner answer set, so we define our own first-class one.
-/

/-- A symbolic answer to a comparison question (Lecture 1, p. 3, Definition 1).

`PrefValue.prefers a` records "the element `a` is the preferred one";
`PrefValue.indiff` records "indifferent". These are opaque labels representing
verbal answers — `prefers` is *not* derived from any pre-existing order on `X`. -/
inductive PrefValue (X : Type*) where
  /-- The element `a` is the preferred one. -/
  | prefers (a : X)
  /-- Indifference (the book's symbol `I`). -/
  | indiff

/-- **Definition 1** (Lecture 1, p. 3). *Preferences on a set `X`* are a
questionnaire-answer function `f` together with the book's two consistency
requirements.

`f x y` is the answer to the question `Q(x, y)` ("how do you compare `x` to
`y`?"). It is meaningful only on **distinct** pairs (the book defines `f` on
pairs of *distinct* elements; the diagonal `x = x` is deliberately outside the
domain). The three book values are encoded as in the module docstring above.

The structure bundles, as fields, exactly the book's data and laws:

* `legal` — the "legal answer" requirement: on every distinct pair `(x, y)` the
  answer names one of the two alternatives, i.e. `prefers x`, `prefers y`, or
  `indiff` (totality + single-valuedness: `f` is a function, hence single-valued;
  this field rules out an answer that names some *third* element);
* `no_order_effect` — `f x y = f y x`, the book's "No order effect" (literal
  equality of the named winner, semantic reading; see the ledger entry `L01-D1`);
* `trans_pref` — if `x` beats `y` and `y` beats `z` then `x` beats `z`;
* `trans_indiff` — if `x ∼ y` and `y ∼ z` (both `indiff`) then `x ∼ z`.

The two transitivity fields are the book's two one-way implications (strict→strict
and `I`→`I`); the book imposes nothing on the mixed cases, so neither is an `iff`
and no mixed case is constrained here.

Hypotheses on the carrier `X`: **none** beyond `f` itself — no finiteness, no
order, no `DecidableEq`, no nonemptiness; the universal laws are stated with
explicit `x ≠ y`, … side conditions so the distinct-pairs domain needs no
typeclass on `X`. -/
structure Preferences (X : Type*) where
  /-- The questionnaire-answer function: `f x y` is the answer to `Q(x, y)`.
  Only meaningful on distinct pairs (the laws below carry `≠` side conditions). -/
  f : X → X → PrefValue X
  /-- "Legal answer": on a distinct pair, `f x y` names `x`, names `y`, or is
  `indiff` — never some third element. -/
  legal : ∀ x y : X, x ≠ y →
    f x y = PrefValue.prefers x ∨ f x y = PrefValue.prefers y ∨ f x y = PrefValue.indiff
  /-- **No order effect** (book): `f (x, y) = f (y, x)` for distinct `x, y`. -/
  no_order_effect : ∀ x y : X, x ≠ y → f x y = f y x
  /-- **Transitivity, strict part** (book): if the answer to `Q(x, y)` is
  "`x` preferred" and to `Q(y, z)` is "`y` preferred", then the answer to
  `Q(x, z)` is "`x` preferred". Stated for pairwise-distinct `x, y, z`. -/
  trans_pref : ∀ x y z : X, x ≠ y → y ≠ z → x ≠ z →
    f x y = PrefValue.prefers x → f y z = PrefValue.prefers y →
    f x z = PrefValue.prefers x
  /-- **Transitivity, indifference part** (book): if `Q(x, y)` and `Q(y, z)` are
  both "indifferent", then so is `Q(x, z)`. Stated for pairwise-distinct
  `x, y, z`. -/
  trans_indiff : ∀ x y z : X, x ≠ y → y ≠ z → x ≠ z →
    f x y = PrefValue.indiff → f y z = PrefValue.indiff →
    f x z = PrefValue.indiff

/-!
## Claim — strict-then-indifferent composition (Lecture 1, p. 5)

In the section *"Did we require too little?"* (Lecture 1, p. 5) the book observes
that one further consistency condition, which one *might* have wanted to impose on
a preference, was deliberately left out of Definition 1 because it **already
follows** from the conditions imposed there. The book's words:

> *"For example, if `f(x, y) = x ≻ y` and `f(y, z) = I`, we would naturally expect
> that `f(x, z) = x ≻ z`. However, this additional consistency condition was not
> included in the above definition because it actually follows from the other
> conditions …"*

and it then proves the implication by contradiction (ruling out `f(x, z) = I` and
`f(x, z) = z ≻ x` via no-order-effect and the two transitivity clauses).

So this is a **Claim** (a derived property of preferences), holding for *every*
preferences function `f` of Definition 1. It is stated and proved below, following
the book's by-contradiction argument (the two alternative outcomes `f(x, z) = I`
and `f(x, z) = z ≻ x` are each ruled out via no-order-effect and the two
transitivity clauses, leaving `f(x, z) = x ≻ z`).

Encoding (reusing the `L01-D1` vocabulary, see the module docstring and ledger
`L01-D1`): `f(x, y) = x ≻ y ≡ p.f x y = PrefValue.prefers x`, `f(y, z) = I ≡
p.f y z = PrefValue.indiff`, and the conclusion `f(x, z) = x ≻ z ≡
p.f x z = PrefValue.prefers x`.

Distinctness side conditions (`x ≠ y`, `y ≠ z`, `x ≠ z`): the book's `f` is only
defined on **distinct** pairs (Definition 1), so each of `f(x, y)`, `f(y, z)`,
`f(x, z)` is meaningful only on a distinct pair; pairwise-distinctness is the
minimal well-definedness requirement and is exactly what the structure's own
fields carry (`legal`, `no_order_effect`, `trans_pref`, `trans_indiff`). See the
ledger entry `L01-C1`.
-/

/-- **Claim** (Lecture 1, p. 5, *"Did we require too little?"*). For any
preferences `p` of Definition 1 and any pairwise-distinct `x, y, z`: if `x` is
strictly preferred to `y` (`f(x, y) = x ≻ y`) and `y, z` are indifferent
(`f(y, z) = I`), then `x` is strictly preferred to `z` (`f(x, z) = x ≻ z`).

The book proves this from the Definition-1 conditions (no order effect and the two
transitivity clauses); it is a *derived* property, not a new assumption. -/
theorem Preferences.strict_trans_indiff {X : Type*} (p : Preferences X)
    (x y z : X) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hpref : p.f x y = PrefValue.prefers x) (hindiff : p.f y z = PrefValue.indiff) :
    p.f x z = PrefValue.prefers x := by
  -- Following the book's proof by contradiction (Lecture 1, p. 5): the legal
  -- answer to `Q(x, z)` is `prefers x`, `prefers z`, or `indiff`; we rule out the
  -- last two, leaving `prefers x`.
  rcases p.legal x z hxz with h | h | h
  · -- `f(x, z) = x ≻ z`: this is the goal.
    exact h
  · -- `f(x, z) = z ≻ x` is impossible: by no-order-effect `f(z, x) = z ≻ x`, then
    -- with `f(x, y) = x ≻ y` strict transitivity gives `f(z, y) = z ≻ y`, but
    -- `f(z, y) = f(y, z) = I`, a contradiction.
    exfalso
    have hzx : p.f z x = PrefValue.prefers z := by
      rw [p.no_order_effect z x (Ne.symm hxz)]; exact h
    have hzy : p.f z y = PrefValue.prefers z :=
      p.trans_pref z x y (Ne.symm hxz) hxy (Ne.symm hyz) hzx hpref
    have hzy' : p.f z y = PrefValue.indiff := by
      rw [p.no_order_effect z y (Ne.symm hyz)]; exact hindiff
    rw [hzy] at hzy'
    simp at hzy'
  · -- `f(x, z) = I` is impossible: by no-order-effect `f(z, y) = f(y, z) = I`, then
    -- indifference transitivity gives `f(x, y) = I`, contradicting `f(x, y) = x ≻ y`.
    exfalso
    have hzy : p.f z y = PrefValue.indiff := by
      rw [p.no_order_effect z y (Ne.symm hyz)]; exact hindiff
    have hxy' : p.f x y = PrefValue.indiff :=
      p.trans_indiff x z y hxz (Ne.symm hyz) hxy h hzy
    rw [hpref] at hxy'
    simp at hxy'

/-!
## Claim — indifferent-then-strict composition (Lecture 1, p. 5)

In the same section *"Did we require too little?"* (Lecture 1, p. 5), immediately
after the strict-then-indifferent property (`L01-C1`), the book records the
companion property introduced by "Similarly, …":

> *"Similarly, note that for any preferences `f`, we have that if `f(x, y) = I`
> and `f(y, z) = y ≻ z`, then `f(x, z) = x ≻ z`."*

This is the **second** of the two consistency properties in that passage and the
parallel of `L01-C1`: there strict preference was composed with indifference; here
indifference is composed with strict preference, and the result is again strict
preference. The book states it as analogous and supplies no separate proof, so —
like `L01-C1` — it is a **Claim** (a derived property of every Definition-1
preferences function `f`), stated and proved below as its own named top-level
theorem following the same by-contradiction argument (the two alternative outcomes
`f(x, z) = z ≻ x` and `f(x, z) = I` are each ruled out via no-order-effect and the
two transitivity clauses, leaving `f(x, z) = x ≻ z`).

Encoding (reusing the `L01-D1` vocabulary, see the module docstring and ledger
`L01-D1`): `f(x, y) = I ≡ p.f x y = PrefValue.indiff`, `f(y, z) = y ≻ z ≡
p.f y z = PrefValue.prefers y`, and the conclusion `f(x, z) = x ≻ z ≡
p.f x z = PrefValue.prefers x`.

Distinctness side conditions (`x ≠ y`, `y ≠ z`, `x ≠ z`): the book's `f` is only
defined on **distinct** pairs (Definition 1), so each of `f(x, y)`, `f(y, z)`,
`f(x, z)` is meaningful only on a distinct pair; pairwise-distinctness is the
minimal well-definedness requirement, exactly as for `L01-C1`. See the ledger
entry `L01-C2`.
-/

/-- **Claim** (Lecture 1, p. 5, *"Did we require too little?"*, the "Similarly,…"
property). For any preferences `p` of Definition 1 and any pairwise-distinct
`x, y, z`: if `x, y` are indifferent (`f(x, y) = I`) and `y` is strictly preferred
to `z` (`f(y, z) = y ≻ z`), then `x` is strictly preferred to `z`
(`f(x, z) = x ≻ z`).

This is the companion to `Preferences.strict_trans_indiff` (`L01-C1`): there strict
preference is composed with indifference; here indifference is composed with strict
preference. The book asserts it as analogous, derived from the Definition-1
conditions (no order effect and the two transitivity clauses); it is a *derived*
property, not a new assumption. -/
theorem Preferences.indiff_trans_strict {X : Type*} (p : Preferences X)
    (x y z : X) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hindiff : p.f x y = PrefValue.indiff) (hpref : p.f y z = PrefValue.prefers y) :
    p.f x z = PrefValue.prefers x := by
  -- Parallel to `strict_trans_indiff` (`L01-C1`): the legal answer to `Q(x, z)` is
  -- `prefers x`, `prefers z`, or `indiff`; we rule out the last two, leaving
  -- `prefers x`.
  rcases p.legal x z hxz with h | h | h
  · -- `f(x, z) = x ≻ z`: this is the goal.
    exact h
  · -- `f(x, z) = z ≻ x` is impossible: by no-order-effect `f(z, x) = z ≻ x`, then
    -- with `f(y, z) = y ≻ z` strict transitivity `trans_pref y z x` gives
    -- `f(y, x) = y ≻ x`, but `f(y, x) = f(x, y) = I`, a contradiction.
    exfalso
    have hzx : p.f z x = PrefValue.prefers z := by
      rw [p.no_order_effect z x (Ne.symm hxz)]; exact h
    have hyx : p.f y x = PrefValue.prefers y :=
      p.trans_pref y z x hyz (Ne.symm hxz) (Ne.symm hxy) hpref hzx
    have hyx' : p.f y x = PrefValue.indiff := by
      rw [p.no_order_effect y x (Ne.symm hxy)]; exact hindiff
    rw [hyx] at hyx'
    simp at hyx'
  · -- `f(x, z) = I` is impossible: by no-order-effect `f(y, x) = f(x, y) = I`, then
    -- with `f(x, z) = I` indifference transitivity `trans_indiff y x z` gives
    -- `f(y, z) = I`, contradicting `f(y, z) = y ≻ z`.
    exfalso
    have hyx : p.f y x = PrefValue.indiff := by
      rw [p.no_order_effect y x (Ne.symm hxy)]; exact hindiff
    have hyz' : p.f y z = PrefValue.indiff :=
      p.trans_indiff y x z (Ne.symm hxy) hxz hyz hyx h
    rw [hpref] at hyz'
    simp at hyz'

/-!
## Definition 2 — preferences as a binary "at least as good as" relation (Lecture 1, p. 6)

The book (Lecture 1, p. 6, Definition 2) gives the *conventional* formalization of
preferences, an alternative to Definition 1's questionnaire-answer function `f`.
Here a preference is a single binary relation `≿` on `X` (the weak "at least as
preferred as / at least as good as" relation; `x ≿ y` is "x is at least as
preferred as y", the agent's "Yes" to the question `R(x, y)`). The relation is
called *preferences on `X`* iff it satisfies all three conditions:

* **Reflexivity:** for every `x`, `x ≿ x`;
* **Completeness:** for every pair of *distinct* `x, y` (i.e. `x ≠ y`),
  `x ≿ y` or `y ≿ x` (inclusive "or" — the simultaneous case is indifference);
* **Transitivity:** for every `x, y, z`, if `x ≿ y` and `y ≿ z` then `x ≿ z`.

This is an independent, alternative formalization: Definition 2 does **not** depend
on Definition 1 (the equivalence of the two is a *later* discussion, not part of
this definition). The whole definition is phrased purely in terms of the one weak
relation `≿`; the strict `≻` and indifference `∼` are *derived* notions the book
introduces later, not part of Definition 2.

### Modeling decision (the central choice — see ledger `L01-D2`)

The three conditions are reflexivity (`Std.Refl`-shaped) + completeness **on
distinct pairs** + transitivity (`IsTrans`-shaped). Mathlib's nearest notion of
"completeness" is `Std.Total r := ∀ x y, r x y ∨ r y x`, which is completeness on
**all** pairs (it includes `x = y`, hence already implies reflexivity). The book
instead writes reflexivity as a *separate* condition and restricts completeness to
*distinct* pairs `x ≠ y` — a deliberate, load-bearing shape. The two formulations
are equivalent in their total effect (reflexivity + completeness-on-distinct-pairs
⟺ completeness-on-all-pairs), but they are **not** literally the same set of
conditions. To stay faithful (CLAUDE.md §6.1: faithfulness over convenience) we
preserve the book's exact shape — reflexivity separate, completeness only for
`x ≠ y` — rather than collapsing into `Std.Total`. Mathlib has no purpose-built
structure for "separate reflexivity + completeness-on-distinct-pairs +
transitivity", so we bundle the three conditions as a first-class native structure
(CLAUDE.md §2.2), reusing no order typeclass that would smuggle in extra conditions
(antisymmetry from `IsLinearOrder`, all-pairs totality from `Std.Total`, …). The
carrier `X` carries **no** typeclass — no finiteness, order, decidability, or
nonemptiness (CLAUDE.md §7 red lines 4–6); the universal laws are stated directly,
and the only side condition is the explicit `x ≠ y` on completeness.
-/

/-- **Definition 2** (Lecture 1, p. 6). *Preferences on a set `X`*, in the
conventional binary-relation form: a relation `rel : X → X → Prop` (the book's
weak "at least as preferred as" relation `≿`, with `rel x y` read "`x ≿ y`")
together with the book's three defining conditions.

The structure bundles, as fields, exactly the book's three conditions:

* `refl` — **reflexivity**: `∀ x, x ≿ x`;
* `complete` — **completeness on distinct pairs**: `∀ x y, x ≠ y → x ≿ y ∨ y ≿ x`
  (the `x ≠ y` restriction is the book's; the "or" is inclusive — the simultaneous
  case `x ≿ y ∧ y ≿ x` is indifference, not excluded);
* `trans` — **transitivity**: `∀ x y z, x ≿ y → y ≿ z → x ≿ z`.

Hypotheses on the carrier `X`: **none** beyond `rel` itself — no finiteness, order,
`DecidableEq`, or nonemptiness; the book imposes nothing on `X`. -/
structure WeakPreference (X : Type*) where
  /-- The weak "at least as preferred as" relation: `rel x y` is the book's
  `x ≿ y` ("`x` is at least as preferred as `y`"). -/
  rel : X → X → Prop
  /-- **Reflexivity** (book): every alternative is at least as good as itself. -/
  refl : ∀ x : X, rel x x
  /-- **Completeness** (book): any two *distinct* alternatives are comparable —
  for `x ≠ y`, `x ≿ y` or `y ≿ x` (inclusive "or"). The `x ≠ y` restriction is
  the book's; reflexivity is kept as the separate field `refl`. -/
  complete : ∀ x y : X, x ≠ y → rel x y ∨ rel y x
  /-- **Transitivity** (book): if `x ≿ y` and `y ≿ z` then `x ≿ z`. -/
  trans : ∀ x y z : X, rel x y → rel y z → rel x z

/-!
## The equivalence of the two definitions — the `Translation` correspondence (Lecture 1, pp. 7–9)

In the section *"The Equivalence of the Two Definitions"* (Lecture 1, pp. 7–9,
organized around **Table 1.1**) the book constructs a map it names **`Translation`**
and proves it is a *one-to-one correspondence (bijection)* between the set of
Definition-1 preferences and the set of Definition-2 preferences on `X`. The result
is stated and proved in prose, unnumbered.

`Translation` sends a Definition-1 preference `f` to the weak relation `≿` read off
Table 1.1: for **distinct** `x, y`,

* `f(x, y) = x ≻ y`  ↦  `x ≿ y` Yes, `y ≿ x` No;
* `f(x, y) = I`      ↦  `x ≿ y` Yes, `y ≿ x` Yes;
* `f(x, y) = y ≻ x`  ↦  `x ≿ y` No,  `y ≿ x` Yes;

and on the **diagonal** `x ≿ x` is Yes by the book's standing convention ("we assume
the answers to all questions `R(x, x)` are Yes"). Equivalently, for distinct `x, y`:
`x ≿ y` iff `f(x, y) ∈ {x ≻ y, I}`; the diagonal is pinned by the convention. This is
captured by `translationRel` below: `x ≿ y := (x = y) ∨ (f x y = prefers x) ∨
(f x y = indiff)`.

### The carrier-mismatch decision (the central modeling choice — see ledger `L01-T1`)

The two sides have **different carriers**. A Definition-1 preference is a response to
`Q` defined **only on distinct pairs** (the off-diagonal); a Definition-2 preference
is a response to `R` on **all** pairs (the diagonal pinned by the convention). The
book is explicit that "the classification of a response to `R` as a preference
requires only the specification of the answers to questions `R(x, y)` where `x ≠ y`",
and it states one-to-one-ness as: *two different responses to `Q` differ on some
question `Q(x, y)`* — i.e. equality of `Q`-responses is equality **on distinct
pairs**. The book's `f` never carries a diagonal value.

In Lean `Preferences X` is a structure whose field `f : X → X → PrefValue X` is a
*total* Lean function: `f x x` exists but is **unconstrained** (no `Preferences` law
touches the diagonal — see `L01-D1`). Two `Preferences` that differ only at this
unused diagonal value are the *same* response to `Q` in the book, yet **distinct**
Lean terms. So a literal `Preferences X ≃ WeakPreference X` (a Mathlib `Equiv`) would
be **unfaithful**: its round-trip law `TranslationInv (Translation p) = p` is *false*
in general — `Translation` forgets the diagonal junk, which no inverse can recover —
so that `Equiv` does not exist. Shipping it would be a DRIFT (a false claim disguised
as a packaging convenience). We **reject** the `Equiv` packaging.

Instead we render the bijection exactly as the book states and proves it, on the
carrier the book actually uses — as the conjunction of its three formal parts, each a
named top-level theorem on the **off-diagonal** data:

* **codomain correctness** — `Translation p` is a Definition-2 preference (the `def`
  `Translation : Preferences X → WeakPreference X` packages this; its three field
  obligations are the named lemmas `translationRel_refl/_complete/_trans`);
* **one-to-one** — `Translation_injOn_distinct`: if `Translation p₁ = Translation p₂`
  then `p₁` and `p₂` agree on every **distinct** pair (the book's exact injectivity
  statement; it makes no claim about the unused diagonal, so it is faithful and not a
  DRIFT);
* **onto** — `Translation_surjective`: every Definition-2 preference is `Translation`
  of some Definition-1 preference.

The book's *interpretation-preserving* content (part 4) — `x ≻ y` ↔ "`x ≿ y` and not
`y ≿ x`", and `I` ↔ "`x ≿ y` and `y ≿ x`" — is not a separate axiom but the table
read back; it is captured by the two named lemmas `Translation_prefers_iff` and
`Translation_indiff_iff`. (The book's broader "same mental attitudes" gloss is
informal and not formalizable as a checkable proposition; we capture only its precise
table content.)

We add **no** typeclass on `X` (no `Fintype`/`DecidableEq`/`Nonempty`/order); the book
imposes none. The surjectivity witness's reverse table-reading needs to *decide* `≿`,
which the prover may supply classically — that is a proof-internal matter and is
**not** an instance on `X` in any of these signatures.
-/

variable {X : Type*}

/-- The relation `≿` that `Translation` reads off Table 1.1 from a Definition-1
preference `p` (Lecture 1, p. 8, Table 1.1). For **distinct** `x, y`, `x ≿ y` iff
`p.f x y` answers `prefers x` or `indiff`; the diagonal `x ≿ x` is `True` by the
book's standing convention that every `R(x, x)` is answered Yes. -/
def translationRel (p : Preferences X) (x y : X) : Prop :=
  x = y ∨ p.f x y = PrefValue.prefers x ∨ p.f x y = PrefValue.indiff

/-- **Codomain correctness — reflexivity** (Lecture 1, p. 8; the standing convention
`R(x, x) =` Yes). The relation `translationRel p` is reflexive. An auxiliary obligation
of `Translation` (the `refl` field of the resulting `WeakPreference`). -/
theorem translationRel_refl (p : Preferences X) (x : X) : translationRel p x x := by
  -- The `x = y` disjunct of `translationRel` (the book's standing convention
  -- `R(x, x) =` Yes) holds reflexively.
  left
  rfl

/-- **Codomain correctness — completeness** (Lecture 1, p. 8: "in each of the three
rows of Table 1.1 at least one of `R(x, y)`, `R(y, x)` is Yes"). For distinct `x, y`,
`translationRel p` satisfies `x ≿ y ∨ y ≿ x`. An auxiliary obligation of `Translation`
(the `complete` field of the resulting `WeakPreference`). -/
theorem translationRel_complete (p : Preferences X) (x y : X) (h : x ≠ y) :
    translationRel p x y ∨ translationRel p y x := by
  -- The book: "in each of the three rows of Table 1.1 at least one of
  -- `R(x, y)`, `R(y, x)` is Yes." Case on the legal answer to `Q(x, y)`.
  rcases p.legal x y h with hpref | hpref | hindiff
  · -- `f(x, y) = x ≻ y`: then `x ≿ y` Yes.
    exact Or.inl (Or.inr (Or.inl hpref))
  · -- `f(x, y) = y ≻ x`: then by no-order-effect `f(y, x) = y ≻ x`, so `y ≿ x` Yes.
    refine Or.inr (Or.inr (Or.inl ?_))
    rw [p.no_order_effect y x (Ne.symm h)]; exact hpref
  · -- `f(x, y) = I`: then `x ≿ y` Yes (and also `y ≿ x`).
    exact Or.inl (Or.inr (Or.inr hindiff))

/-- **Codomain correctness — transitivity** (Lecture 1, p. 8: derived from the
transitivity of `f`). `translationRel p` is transitive. An auxiliary obligation of
`Translation` (the `trans` field of the resulting `WeakPreference`). -/
theorem translationRel_trans (p : Preferences X) (x y z : X)
    (hxy : translationRel p x y) (hyz : translationRel p y z) :
    translationRel p x z := by
  -- The book: "if `R(x, y)` and `R(y, z)` are Yes then `Q(x, y) ∈ {x ≻ y, I}` and
  -- `Q(y, z) ∈ {y ≻ z, I}`; transitivity of `f` gives `Q(x, z) ∈ {x ≻ z, I}`,
  -- so `R(x, z)` is Yes." First clear the degenerate cases where two of the
  -- three elements coincide, via the `x = z` disjunct of `translationRel`.
  by_cases hxz : x = z
  · exact Or.inl hxz
  by_cases hxy' : x = y
  · -- `x = y`: the goal `translationRel p x z` is exactly `hyz` rewritten.
    subst hxy'; exact hyz
  by_cases hyz' : y = z
  · -- `y = z`: the goal is exactly `hxy` rewritten.
    subst hyz'; exact hxy
  -- Now `x, y, z` are pairwise distinct, so the `x = y` / `y = z` disjuncts of
  -- `hxy` / `hyz` are impossible and we keep only the `f`-value disjuncts.
  rcases hxy with hxyeq | hpx | hix
  · exact absurd hxyeq hxy'
  all_goals rcases hyz with hyzeq | hpy | hiy
  -- `f x y = x ≻ y`:
  · exact absurd hyzeq hyz'
  · -- with `f y z = y ≻ z` ⇒ `f x z = x ≻ z` (strict transitivity field).
    exact Or.inr (Or.inl (p.trans_pref x y z hxy' hyz' hxz hpx hpy))
  · -- with `f y z = I` ⇒ `f x z = x ≻ z` (`strict_trans_indiff`, `L01-C1`).
    exact Or.inr (Or.inl (p.strict_trans_indiff x y z hxy' hyz' hxz hpx hiy))
  -- `f x y = I`:
  · exact absurd hyzeq hyz'
  · -- with `f y z = y ≻ z` ⇒ `f x z = x ≻ z` (`indiff_trans_strict`, `L01-C2`).
    exact Or.inr (Or.inl (p.indiff_trans_strict x y z hxy' hyz' hxz hix hpy))
  · -- with `f y z = I` ⇒ `f x z = I` (indifference transitivity field).
    exact Or.inr (Or.inr (p.trans_indiff x y z hxy' hyz' hxz hix hiy))

/-- **`Translation`** (Lecture 1, pp. 7–9, Table 1.1): the map sending each
Definition-1 preference `p` to the Definition-2 preference `≿` read off Table 1.1
left-to-right (the relation `translationRel p`, shown to be reflexive, complete, and
transitive by the three lemmas above). This is the forward map of the book's
one-to-one correspondence. -/
def Translation (p : Preferences X) : WeakPreference X where
  rel := translationRel p
  refl := translationRel_refl p
  complete := translationRel_complete p
  trans := translationRel_trans p

/-- **One-to-one** (Lecture 1, p. 8: "for any two different responses to `Q` there is
a question `Q(x, y)` for which the responses differ; therefore the corresponding
responses to `R` differ"). Contrapositive form, on the book's carrier: if
`Translation p₁ = Translation p₂` then `p₁` and `p₂` give the same answer on every
**distinct** pair. (The book's "responses to `Q`" live on distinct pairs only; this
makes **no** claim about the unused diagonal value of `f`, faithfully matching the
book's notion of equality of `Q`-responses.) -/
theorem Translation_injOn_distinct (p₁ p₂ : Preferences X)
    (h : Translation p₁ = Translation p₂) :
    ∀ x y : X, x ≠ y → p₁.f x y = p₂.f x y := by
  -- From `Translation p₁ = Translation p₂` the underlying relations agree
  -- pointwise; the book's `Q`-answer on a distinct pair is fully determined by
  -- the pair of `R`-answers (Table 1.1 read back), so equal `R`-answers force
  -- equal `Q`-answers. We argue directly from `translationRel` to stay
  -- self-contained (the `iff` lemmas are declared later in the file).
  intro x y hxy
  have hrel : translationRel p₁ = translationRel p₂ := congrArg WeakPreference.rel h
  -- Pointwise relation agreement on the pair and its swap.
  have hxy12 : translationRel p₁ x y ↔ translationRel p₂ x y := by rw [hrel]
  have hyx12 : translationRel p₁ y x ↔ translationRel p₂ y x := by rw [hrel]
  -- `no_order_effect` lets us read every `≿`-answer off `p.f x y` (and `p.f y x`).
  have hne1 : p₁.f y x = p₁.f x y := p₁.no_order_effect y x (Ne.symm hxy)
  have hne2 : p₂.f y x = p₂.f x y := p₂.no_order_effect y x (Ne.symm hxy)
  -- Unfold the four relevant `translationRel` facts to plain disjunctions on
  -- `p.f x y` (the `x = y` / `y = x` disjuncts are killed by `hxy`, and `hne1`/
  -- `hne2` rewrite the swapped-pair answers back onto `p.f x y`).
  simp only [translationRel, hxy, Ne.symm hxy, hne1, hne2, false_or] at hxy12 hyx12
  -- A legal answer on a distinct pair is one of three values; substitute `p₁`'s and
  -- `p₂`'s answers and let `hxy12`/`hyx12` decide. The two `iff`s pin the value:
  -- `prefers x` ↔ (xy-side Yes, yx-side No); `prefers y` ↔ (No, Yes); `indiff` ↔
  -- (Yes, Yes). `x ≠ y` makes the three `PrefValue`s pairwise distinct, so `simp`
  -- closes each of the nine combinations (the six off-diagonal ones contradict an
  -- `iff`, the three diagonal ones are the goal).
  rcases p₁.legal x y hxy with h1 | h1 | h1 <;>
    rcases p₂.legal x y hxy with h2 | h2 | h2 <;>
    rw [h1, h2] <;>
    rw [h1, h2] at hxy12 hyx12 <;>
    simp_all

/-- Auxiliary (internal helper for `Translation_surjective`; not a book item, not
registered in the ledger — CLAUDE.md §2.8). The Definition-1 questionnaire answer
obtained by reading Table 1.1 **right-to-left** from a Definition-2 relation `≿`
(`= w.rel`): on the pair `(x, y)`, answer `x ≻ y` / `y ≻ x` / `I` according to which
of `R(x, y)`, `R(y, x)` are Yes. The diagonal and the (completeness-excluded)
"both No" case fall to `indiff`. Needs the classical decidability of `≿` (a
proof-internal use, not a typeclass on `X`), hence `noncomputable`. -/
noncomputable def invPrefF (w : WeakPreference X) (x y : X) : PrefValue X :=
  open Classical in
  if w.rel x y then (if w.rel y x then PrefValue.indiff else PrefValue.prefers x)
  else (if w.rel y x then PrefValue.prefers y else PrefValue.indiff)

/-- Auxiliary (internal helper for `Translation_surjective`). `invPrefF` is symmetric
in its arguments — the book's "no order effect" for the reconstructed `f`, holding for
**all** pairs (the four `(R(x,y), R(y,x))` Boolean patterns map to the same value under
the swap). -/
theorem invPrefF_symm (w : WeakPreference X) (x y : X) :
    invPrefF w x y = invPrefF w y x := by
  classical
  unfold invPrefF
  by_cases hxy : w.rel x y <;> by_cases hyx : w.rel y x <;>
    simp [hxy, hyx]

/-- Auxiliary (internal helper for `Translation_surjective`). On a **distinct** pair,
`invPrefF w x y = x ≻ y` exactly reads back the table row "`R(x, y)` Yes, `R(y, x)`
No" — i.e. `x ≿ y` and not `y ≿ x`. -/
theorem invPrefF_prefers_iff (w : WeakPreference X) {x y : X} (hxy : x ≠ y) :
    invPrefF w x y = PrefValue.prefers x ↔ (w.rel x y ∧ ¬ w.rel y x) := by
  classical
  unfold invPrefF
  by_cases h1 : w.rel x y <;> by_cases h2 : w.rel y x <;>
    simp [h1, h2, hxy.symm]

/-- Auxiliary (internal helper for `Translation_surjective`). On a **distinct** pair,
`invPrefF w x y = I` reads back the table row "`R(x, y)` Yes and `R(y, x)` Yes" — i.e.
`x ≿ y` and `y ≿ x`. (The completeness-excluded "both No" row never occurs for a
genuine Definition-2 preference, but the equivalence below only needs the `≿`-data
that completeness in fact supplies; we phrase it as the Table-1.1 row directly.) -/
theorem invPrefF_indiff_iff (w : WeakPreference X) {x y : X}
    (hcomp : w.rel x y ∨ w.rel y x) :
    invPrefF w x y = PrefValue.indiff ↔ (w.rel x y ∧ w.rel y x) := by
  classical
  unfold invPrefF
  rcases hcomp with h1 | h2
  · by_cases h2 : w.rel y x <;> simp [h1, h2]
  · by_cases h1 : w.rel x y <;> simp [h1, h2]

/-- **Onto** (Lecture 1, pp. 8–9: "the range of `Translation` includes all preferences
of definition 2 — reading Table 1.1 right-to-left gives a Definition-1 preference `f`
that `Translation` converts into `≿`"). Every Definition-2 preference `w` is
`Translation p` for some Definition-1 preference `p`. -/
theorem Translation_surjective (w : WeakPreference X) :
    ∃ p : Preferences X, Translation p = w := by
  classical
  -- The witness: read Table 1.1 right-to-left (`invPrefF`). We must check it is a
  -- Definition-1 preference and that `Translation` sends it back to `w`.
  refine ⟨{ f := invPrefF w
            legal := ?_
            no_order_effect := ?_
            trans_pref := ?_
            trans_indiff := ?_ }, ?_⟩
  · -- legal: `invPrefF w x y` is by construction `prefers x`, `prefers y`, or `indiff`.
    intro x y _
    unfold invPrefF
    by_cases hxy : w.rel x y <;> by_cases hyx : w.rel y x <;>
      simp [hxy, hyx]
  · -- no_order_effect
    intro x y _
    exact invPrefF_symm w x y
  · -- trans_pref: book's argument. `f(x,y)=x≻y` and `f(y,z)=y≻z` mean `x≿y ∧ ¬y≿x`
    -- and `y≿z ∧ ¬z≿y`; transitivity of `≿` gives `x≿z`, and `¬z≿x` since `z≿x`
    -- with `x≿y` would force `z≿y`.
    intro x y z hxy hyz hxz hpxy hpyz
    rw [invPrefF_prefers_iff w hxy] at hpxy
    rw [invPrefF_prefers_iff w hyz] at hpyz
    rw [invPrefF_prefers_iff w hxz]
    obtain ⟨hxy_r, hnyx⟩ := hpxy
    obtain ⟨hyz_r, hnzy⟩ := hpyz
    refine ⟨w.trans x y z hxy_r hyz_r, ?_⟩
    intro hzx
    exact hnzy (w.trans z x y hzx hxy_r)
  · -- trans_indiff: book's argument. `f(x,y)=I` and `f(y,z)=I` mean `x≿y, y≿x` and
    -- `y≿z, z≿y`; transitivity of `≿` gives both `x≿z` and `z≿x`, so `f(x,z)=I`.
    intro x y z hxy hyz hxz hixy hiyz
    rw [invPrefF_indiff_iff w (w.complete x y hxy)] at hixy
    rw [invPrefF_indiff_iff w (w.complete y z hyz)] at hiyz
    obtain ⟨hxy_r, hyx_r⟩ := hixy
    obtain ⟨hyz_r, hzy_r⟩ := hiyz
    have hxz_r : w.rel x z := w.trans x y z hxy_r hyz_r
    have hzx_r : w.rel z x := w.trans z y x hzy_r hyx_r
    rw [invPrefF_indiff_iff w (Or.inl hxz_r)]
    exact ⟨hxz_r, hzx_r⟩
  · -- `Translation` of the witness equals `w`: the relations agree pointwise.
    -- For `x = y` both read Yes (reflexivity / the `x = y` disjunct); for distinct
    -- `x, y`, `translationRel` reads off `invPrefF`, and via the two characterization
    -- helpers it equals `w.rel x y` (completeness rules out the "both No" case).
    obtain ⟨wrel, wrefl, wcomp, wtrans⟩ := w
    simp only [Translation, WeakPreference.mk.injEq]
    funext x y
    apply propext
    change (x = y ∨ invPrefF ⟨wrel, wrefl, wcomp, wtrans⟩ x y = PrefValue.prefers x ∨
        invPrefF ⟨wrel, wrefl, wcomp, wtrans⟩ x y = PrefValue.indiff) ↔ wrel x y
    by_cases hxy : x = y
    · subst hxy
      simp only [true_or, true_iff]
      exact wrefl x
    · constructor
      · rintro (heq | hpref | hind)
        · exact absurd heq hxy
        · exact ((invPrefF_prefers_iff _ hxy).mp hpref).1
        · exact ((invPrefF_indiff_iff _ (wcomp x y hxy)).mp hind).1
      · intro hrxy
        right
        by_cases hryx : wrel y x
        · right; exact (invPrefF_indiff_iff _ (Or.inl hrxy)).mpr ⟨hrxy, hryx⟩
        · left; exact (invPrefF_prefers_iff _ hxy).mpr ⟨hrxy, hryx⟩

/-- **Interpretation-preserving, strict case** (Lecture 1, p. 7: a `Q`-response "I
prefer `x` to `y`" translates to "`x ≿ y` but not `y ≿ x`"). For distinct `x, y`,
`f(x, y) = x ≻ y` iff `x ≿ y` and not `y ≿ x` under `Translation p`. This is the
table read back, not a new axiom. -/
theorem Translation_prefers_iff (p : Preferences X) (x y : X) (h : x ≠ y) :
    p.f x y = PrefValue.prefers x ↔
      ((Translation p).rel x y ∧ ¬ (Translation p).rel y x) := by
  -- `(Translation p).rel` is definitionally `translationRel p`. By no-order-effect
  -- `p.f y x = p.f x y`, so `≿` on the swapped pair reads off the same `p.f x y`.
  have hyx : p.f y x = p.f x y := p.no_order_effect y x (Ne.symm h)
  simp only [Translation, translationRel, hyx]
  constructor
  · -- Forward: `f(x, y) = x ≻ y` ⇒ `x ≿ y` and not `y ≿ x`.
    intro hpref
    refine ⟨Or.inr (Or.inl hpref), ?_⟩
    rintro (heq | hpy | hind)
    · exact (Ne.symm h) heq
    · rw [hpref] at hpy; rw [PrefValue.prefers.injEq] at hpy; exact h hpy
    · rw [hpref] at hind; exact absurd hind (by simp)
  · -- Backward: `x ≿ y` and not `y ≿ x` ⇒ `f(x, y) = x ≻ y` (rule out `I`).
    rintro ⟨hxy, hnyx⟩
    rcases hxy with heq | hpx | hind
    · exact absurd heq h
    · exact hpx
    · exact absurd (Or.inr (Or.inr hind)) hnyx

/-- **Interpretation-preserving, indifference case** (Lecture 1, pp. 7–8: a
`Q`-response "I am indifferent between `x` and `y`" translates to "`x ≿ y` and
`y ≿ x`"). For distinct `x, y`, `f(x, y) = I` iff `x ≿ y` and `y ≿ x` under
`Translation p`. This is the table read back, not a new axiom. -/
theorem Translation_indiff_iff (p : Preferences X) (x y : X) (h : x ≠ y) :
    p.f x y = PrefValue.indiff ↔
      ((Translation p).rel x y ∧ (Translation p).rel y x) := by
  -- As in the strict case, `p.f y x = p.f x y` by no-order-effect, so both `≿`
  -- directions read off `p.f x y`.
  have hyx : p.f y x = p.f x y := p.no_order_effect y x (Ne.symm h)
  simp only [Translation, translationRel, hyx]
  constructor
  · -- Forward: `f(x, y) = I` ⇒ both `x ≿ y` and `y ≿ x` (the `I` disjunct).
    intro hind
    exact ⟨Or.inr (Or.inr hind), Or.inr (Or.inr hind)⟩
  · -- Backward: `x ≿ y` and `y ≿ x` ⇒ `f(x, y) = I` (rule out the `prefers` cases).
    rintro ⟨hxy, hyx'⟩
    rcases hxy with heq | hpx | hind
    · exact absurd heq h
    · rcases hyx' with heq' | hpy | hind'
      · exact absurd heq' (Ne.symm h)
      · -- `f(x,y) = prefers x` and `= prefers y` ⇒ `x = y`, contradiction.
        rw [hpx] at hpy; rw [PrefValue.prefers.injEq] at hpy; exact absurd hpy h
      · -- `f(x,y) = prefers x` and `= indiff`, contradiction.
        rw [hpx] at hind'; exact absurd hind' (by simp)
    · exact hind

end Rubinstein.Lecture01
