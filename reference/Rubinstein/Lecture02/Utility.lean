/-
Lecture 2 — Utility.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes Lecture 2's core concept, *utility representation of a
preference*. So far it contains:

* **page 12, "The Concept of Utility Representation"** — the (unnumbered,
  italicized) Definition that a real-valued function `U : X → ℝ` *represents* a
  preference `≿`, the derived name *utility function*, and the property that `≿`
  *has a utility representation* (`Represents`, `IsUtilityFunction`,
  `HasUtilityRepresentation`).
* **page 13** — the (unnumbered) Claim that a *strictly increasing transform* of a
  utility function is again a utility function for the same preference
  (`represents_comp_strictMono`).
* **pages 13–14** — the inline *minimal / maximal element of a set* notion
  (`WeakPreference.IsMinimalIn`, `WeakPreference.IsMaximalIn`) and the (unnumbered)
  **Lemma** that every nonempty finite subset `A ⊆ X` has a `≿`-minimal and a
  `≿`-maximal element (`WeakPreference.exists_isMinimalIn_and_isMaximalIn`).
* **page 14** — the (unnumbered) **Claim** that on a *finite* `X` every preference
  `≿` has a utility representation whose values are *natural numbers*
  (`WeakPreference.exists_natValued_representation`).
* **pages 14–15** — the (unnumbered) **Claim** that on a *countable* `X` every
  preference `≿` has a utility representation whose range lies in the open interval
  `(0,1)` (`WeakPreference.exists_representation_range_Ioo`).

The preference `≿` reuses Lecture 1's `WeakPreference X` (its field `rel`), so
this file imports `Rubinstein.Lecture01.Preferences` directly (CLAUDE.md §2.1
reuse; §3.3 one-way dependency, Lecture 2 on Lecture 1).

Import narrowly (CLAUDE.md §3.4): `Mathlib.Data.Real.Basic` supplies `ℝ` with its
standard order `≥` and the `ℕ → ℝ` coercion; `Mathlib.Order.Monotone.Basic` supplies
`StrictMono` and its order-reflection lemma `StrictMono.le_iff_le`;
`Mathlib.Data.Finset.Basic` supplies `Finset` (a finite subset of `X`, carrying no
typeclass on `X`) with `∈` and `Finset.Nonempty`; `Mathlib.Data.Finite.Defs` supplies
the `Finite` typeclass (the book's "finite set `X`"); `Mathlib.Data.Countable.Defs`
supplies the `Countable` typeclass (the book's "countable set `X`", i.e. `∃` injective
`X → ℕ`, finite or countably infinite); `Mathlib.Order.Interval.Set.Defs` supplies
`Set.Ioo` (the open interval `(0,1)`, the required range); the Lecture-1 import supplies
`WeakPreference`. `Mathlib.Order.Antisymmetrization` and `Mathlib.Data.Finset.Sort` are
used only inside the proof of `WeakPreference.exists_natValued_representation` (the
quotient-by-indifference construction of the ℕ-valued representative:
`Antisymmetrization`/`toAntisymmetrization` and `nonempty_orderEmbedding_of_finite_infinite`
respectively) — they add nothing to any signature. `Mathlib.Order.CountableDenseLinearOrder`,
`Mathlib.Order.Interval.Set.IsoIoo`, and `Mathlib.Tactic.Linarith` are likewise used only
inside the proof of `WeakPreference.exists_representation_range_Ioo` (the countable
`(0,1)`-valued construction: `Mathlib.Order.CountableDenseLinearOrder` supplies the Debreu
embedding `Order.embedding_from_countable_to_dense` of a countable linear order into ℝ;
`Mathlib.Order.Interval.Set.IsoIoo` supplies `orderIsoIooNegOneOne`, the order-isomorphism
`ℝ ≃o (-1,1)` used to squash ℝ into the interval; `Mathlib.Tactic.Linarith` supplies the
`linarith` tactic for the arithmetic of that squash) — they too add nothing to any signature.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Countable.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Antisymmetrization
import Mathlib.Data.Finset.Sort
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Tactic.Linarith
import Rubinstein.Lecture01.Preferences

namespace Rubinstein.Lecture02

open Rubinstein.Lecture01

/-!
## Definition — utility representation of a preference (Lecture 2, p. 12)

In the section *"The Concept of Utility Representation"* (Lecture 2, printed p. 12)
Rubinstein defines, in one italicized sentence, three named notions built on a
preference relation `≿` on `X` and a real-valued function `U : X → ℝ`:

> `U` **represents** `≿` if, for all `x, y ∈ X`, `x ≿ y ⟺ U(x) ≥ U(y)`; such a
> `U` is called a **utility function**; and `≿` **has a utility representation**
> if there exists a `U` that represents it.

The definition is a biconditional in two nested layers: "`U` represents `≿`" is
*defined to hold exactly when* the inner universally-quantified biconditional
`∀ x y, (x ≿ y ↔ U x ≥ U y)` holds, and that inner condition is itself an "iff"
in both directions. Higher utility means at least as preferred — the orientation
`x ≿ y ⟺ U(x) ≥ U(y)` (not the reverse) is the book's, stated explicitly on the
page. The quantifiers `∀ x y` range over all of `X`, **including** the diagonal
`x = y` (the book writes "for all `x, y ∈ X`" with no `x ≠ y` restriction; on the
diagonal it reads `x ≿ x ⟺ U(x) ≥ U(x)`, trivially true). This is deliberately
*unrestricted*, unlike Lecture 1's `WeakPreference.complete` field, which is
stated only on distinct pairs — no such restriction is imposed here.

### Modeling decisions

**Reuse of `≿`.** The preference `≿` is Lecture 1's `WeakPreference X`; `x ≿ y`
is `w.rel x y`. The definition uses only that `≿` is a relation — the reflexivity,
completeness, and transitivity carried by `WeakPreference` are the *standing*
meaning of "preference relation" from Lecture 1 (Definition 2), on which the whole
of Lecture 2 rests, not extra conditions invented here.

**No Mathlib order-morphism reuse.** Mathlib's relation morphisms do not match:
`RelHom` (`→r`) captures only the *one-directional* `r a b → s (f a) (f b)`, not
the book's biconditional; `RelEmbedding` (`↪r`) has the biconditional but **bundles
an injectivity field** (`inj'`) the book does **not** require of `U` (a utility
function need not be injective — indifferent alternatives may share a value), so
reusing it would silently strengthen the definition. `OrderEmbedding` / `OrderIso`
additionally demand a `Preorder`/`LE` *typeclass* on `X`, which the book does not
impose (and which would bundle antisymmetry etc.). Mathlib has no purpose-built
notion of a real-valued function representing a relation via `≥` without these
extra conditions, so `Represents` is defined here as a first-class predicate
(CLAUDE.md §§2.1, 2.2, 6.4).

**No typeclass on `X`.** The carrier `X` carries no `Fintype`/`LinearOrder`/
`DecidableEq`/nonemptiness — the book imposes none on this definition. (Finiteness
of `X` enters only *later*, in the existence Theorem, not here.)

**Three named notions from one predicate.** `Represents` is the core predicate;
`IsUtilityFunction` is a definitional alias for the book's *name* "utility
function" (it adds no mathematical content — a utility function is exactly a `U`
that represents `≿`); `HasUtilityRepresentation` is the book's existential
property. Packaging the second and third as thin wrappers over `Represents` lets
later results state their conclusions as `HasUtilityRepresentation ≿` while the
substance lives in one place.
-/

variable {X : Type*}

/-- **`U` represents `≿`** (Lecture 2, p. 12). A real-valued function
`U : X → ℝ` *represents* the preference `w` (`w.rel` is the book's `≿`) when, for
**all** `x, y : X`, `x ≿ y ⟺ U x ≥ U y` — higher utility for the more-preferred
element, in both directions. The universal quantifier is unrestricted (the
diagonal `x = y` included); no injectivity/monotonicity/continuity condition is
imposed on `U`. -/
def Represents (w : WeakPreference X) (U : X → ℝ) : Prop :=
  ∀ x y : X, w.rel x y ↔ U x ≥ U y

/-- **Utility function** (Lecture 2, p. 12). The book's *name* for a `U` that
represents `≿`: `U` is a *utility function* for `w` iff it represents `w`. A
definitional alias for `Represents w U`, adding no mathematical content — recorded
as its own name because the book names it. -/
def IsUtilityFunction (w : WeakPreference X) (U : X → ℝ) : Prop :=
  Represents w U

/-- **`≿` has a utility representation** (Lecture 2, p. 12). The existential
property that some real-valued function represents the preference `w`: there
exists `U : X → ℝ` with `Represents w U`. This is the property later results
conclude of a preference. -/
def HasUtilityRepresentation (w : WeakPreference X) : Prop :=
  ∃ U : X → ℝ, Represents w U

/-!
## Claim — strictly increasing transforms preserve representation (Lecture 2, p. 13)

In the section *"The Concept of Utility Representation"* (Lecture 2, printed p. 13),
immediately after defining representation, Rubinstein states (unnumbered) that a
representation is not unique — any *strictly increasing transform* of a utility
function is again a utility function for the same preference:

> if `U` represents `≿` and `f : ℝ → ℝ` is strictly increasing, then the composite
> `V(x) = f(U(x))` also represents `≿`.

so a representable preference has infinitely many representations. The book's proof
is a chain of biconditionals, for arbitrary `a, b`:
`a ≿ b ⟺ U(a) ≥ U(b) ⟺ f(U(a)) ≥ f(U(b)) ⟺ V(a) ≥ V(b)` — the first step because
`U` represents `≿`, the middle step because `f` is strictly increasing (order-
reflecting on `≥` in *both* directions), the last by the definition of `V`.

### Modeling decisions

**`f` strictly increasing = Mathlib `StrictMono`.** "Strictly increasing
`f : ℝ → ℝ`" is rendered as `StrictMono f`, i.e. `∀ ⦃a b⦄, a < b → f a < f b` — the
book's standard reading, verbatim. `StrictMono` bundles *nothing else* (no
continuity, no surjectivity, no differentiability), so it neither strengthens nor
weakens the hypothesis; and on `ℝ` (a `LinearOrder`) it yields the order-reflecting
`StrictMono.le_iff_le` in both directions, exactly the middle "iff" the book uses.
Mathlib's `StrictMono` is the right vocabulary; no bespoke definition is needed
(CLAUDE.md §§2.1, 6.3).

**Domain of `f` is all of `ℝ`.** `f : ℝ → ℝ` is required strictly increasing on all
of `ℝ`, not merely on the range of `U` — the book writes `f : ℝ → ℝ`. We keep the
faithful `StrictMono f` (everywhere) rather than narrowing to `StrictMonoOn f
(Set.range U)`, even though only values on `range U` are used in the proof.

**`V = f ∘ U`.** The transformed utility function `V(x) = f(U(x))` is rendered as
`f ∘ U` (equivalently `fun x => f (U x)`); the conclusion is `Represents w (f ∘ U)`,
in the book's orientation `a ≿ b ⟺ V(a) ≥ V(b)` (same direction as `U`, no reversal).

**Standing preference structure.** `≿` is Lecture 1's `WeakPreference X`; the Claim
is stated *about* a preference and its conclusion is phrased as "`V` represents `≿`",
so the preference is the standing context (as in the whole lecture). The book's proof
invokes none of reflexivity/completeness/transitivity of `≿` — those laws come bundled
in `WeakPreference` as the standing meaning of "preference", not as extra hypotheses
added here (no carrier typeclass on `X`, matching the book).
-/

/-- **Claim** (Lecture 2, p. 13). If `U` represents the preference `w` (`w.rel` is the
book's `≿`) and `f : ℝ → ℝ` is *strictly increasing*, then the composite `f ∘ U` also
represents `w`. So a representable preference has infinitely many representations —
any strictly increasing transform of a utility function is again a utility function
for the same preference.

The book proves this by the biconditional chain
`a ≿ b ⟺ U(a) ≥ U(b) ⟺ f(U(a)) ≥ f(U(b)) ⟺ (f ∘ U)(a) ≥ (f ∘ U)(b)`, the middle step
using that a strictly increasing `f` reflects `≥` in both directions
(`StrictMono.le_iff_le`). It uses only that `U` represents `w` and that `f` is
strictly increasing — not reflexivity, completeness, or transitivity of `≿`. -/
theorem represents_comp_strictMono (w : WeakPreference X) (U : X → ℝ) (f : ℝ → ℝ)
    (hU : Represents w U) (hf : StrictMono f) : Represents w (f ∘ U) := by
  intro x y
  -- book's chain: x ≿ y ⟺ U x ≥ U y ⟺ f (U x) ≥ f (U y) = (f ∘ U) x ≥ (f ∘ U) y.
  -- first step is `hU x y`; middle step is `StrictMono.le_iff_le` (reflects ≥).
  rw [hU x y, Function.comp_apply, Function.comp_apply, ge_iff_le, ge_iff_le,
    hf.le_iff_le]

/-!
## Minimal / maximal element of a finite set, and their existence (Lecture 2, pp. 13–14)

In the section *"Existence of a Utility Representation"* (Lecture 2, printed p. 13)
Rubinstein defines, inline, the notion of a *minimal element* of a set under a
preference `≿`, and then proves a **Lemma** that every finite (nonempty) subset has
one (and, "similarly", a maximal one). The book's inline definition reads:

> *"an element `a ∈ X` is minimal if `a ≾ x` for any `x ∈ X`"*

where `≾` is the reversed weak relation: `a ≾ x` means "`a` is at most as preferred
as `x`", i.e. `x ≿ a`. So `a` is minimal when it sits at the bottom under `≿` —
every element is at least as preferred as `a`.

The **Lemma** (printed pp. 13–14) then states:

> *"In any finite set `A ⊆ X`, there is a minimal element (similarly, there is a
> maximal element)."*

with proof by induction on `|A|`: the base case is a singleton (its one element is
minimal by **reflexivity**); the inductive step removes an `x`, gets a minimal `y`
of the rest by the inductive hypothesis, and — depending on whether `x ≿ y` or
`y ≿ x` — declares `y` or `x` minimal in all of `A`, the `y ≿ x` case chaining
`z ≿ y ≿ x` by **transitivity**. (**Completeness** makes the two cases exhaustive.)

### Modeling decisions

**Minimal / maximal relative to a set (extractor flag [F2]).** The book's inline
sentence writes the quantifier over `X`, but the concept the Lemma proves and the
next Claim reuses ("the elements minimal *in* `X`", "minimal *in* `X − X₁ − ⋯`") is
minimality **within a given set** `A`. So `IsMinimalIn w A a` is parameterized by
the set `A`, with the quantifier ranging over `x ∈ A`, and requires `a ∈ A` (a
minimal element *of `A`* is an element of `A`). This is the reusable notion; the
book's bare-`X` phrasing is the special case `A = X` (its first, informal mention).

**Not Mathlib's `Minimal` / `IsLeast` / `IsMin`.** Those are stated against an
`LE` / `Preorder` **typeclass** on the carrier. The book's `≿` is a bare relation
(`w.rel`), and `WeakPreference` is deliberately *not* a `Preorder` (it carries
reflexivity + completeness-on-distinct + transitivity in the book's own shape, ledger
`L01-D2`), so reusing them would demand an order-typeclass instance on `X` the book
does not impose (CLAUDE.md §7 red line 6). `IsMinimalIn` / `IsMaximalIn` are therefore
first-class `def`s on `WeakPreference`, matching the project pattern
(`WeakPreference.Indiff` / `.Strict` / `.indiffClass`) and the book's own phrasing —
minimality via the weak `≿`, not the strict `≻`.

**`A` a finite subset = `Finset X` (extractor flag [F1]).** "Finite set `A ⊆ X`" is
rendered `A : Finset X` — literally a finite set of elements of `X`, carrying **no**
typeclass on `X` (no `DecidableEq`, no `Fintype`). Nonemptiness `A.Nonempty` is an
explicit hypothesis: the book's Lemma silently assumes it (its base case is a
singleton, its induction bottoms out at cardinality 1, never 0) and a minimal element
cannot exist in `∅`. This is the extractor's [F1] resolution — the condition must be
present, and it is a genuine external input (the caller must supply a nonempty set),
not laundering.

**Both minimal and maximal in one Lemma (extractor flag [F3]).** The book states the
maximal claim as "(similarly, there is a maximal element)", giving no separate proof.
The Lemma's conclusion is the conjunction of the two existentials, as the book states
them together; `IsMaximalIn` is the symmetric mirror (`a ≿ x` for all `x ∈ A`), the
faithful reading of the book's "similarly".
-/

variable {X : Type*}

/-- **Minimal element of a set** (Lecture 2, p. 13, inline definition, relativized to
a set — extractor flag [F2]). `a` is a *minimal element of `A`* under the preference
`w` (`w.rel` is the book's `≿`) when `a ∈ A` and `a` is at most as preferred as every
element of `A` — the book's `a ≾ x` for all `x ∈ A`, i.e. `x ≿ a` for all `x ∈ A`.
It sits at the bottom of `A` under `≿`. Stated with the weak relation `≿` (not the
strict `≻`), exactly as the book writes it. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsMinimalIn
    (w : WeakPreference X) (A : Finset X) (a : X) : Prop :=
  a ∈ A ∧ ∀ x ∈ A, w.rel x a

/-- **Maximal element of a set** (Lecture 2, pp. 13–14, the "similarly" notion —
extractor flag [F3]). `a` is a *maximal element of `A`* under the preference `w` when
`a ∈ A` and `a` is at least as preferred as every element of `A` — `a ≿ x` for all
`x ∈ A`. It sits at the top of `A` under `≿`. The symmetric mirror of
`WeakPreference.IsMinimalIn`, the faithful reading of the book's "(similarly, there
is a maximal element)". -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsMaximalIn
    (w : WeakPreference X) (A : Finset X) (a : X) : Prop :=
  a ∈ A ∧ ∀ x ∈ A, w.rel a x

/-- *Auxiliary / internal lemma* (not a book item — a reusable helper for the Lemma
below; not registered in `book-reference.md`, per CLAUDE.md §2.8). For a bare relation
`r` on `X` satisfying the three preference laws (reflexivity, completeness on distinct
pairs, transitivity — the fields of `WeakPreference`, here passed as explicit
hypotheses), every nonempty finite `A ⊆ X` has a *bottom* element `a ∈ A` with
`r x a` for all `x ∈ A` (everyone `r`-relates to `a`). This is the single induction
that the Lemma runs twice: once on `w.rel` for the minimal element, once on the flipped
relation `fun x y => w.rel y x` for the maximal element (its symmetric mirror).

The proof is the book's induction on `|A|` via `Finset.Nonempty.cons_induction`
(singleton base, `cons b s` step — no `DecidableEq`/`Fintype`/order typeclass on `X`):
the singleton's element is a bottom by reflexivity; in the step, completeness compares
the added `b` with the inductive bottom `y` of `s`, keeping `y` when `r b y` and
switching to `b` when `r y b` (the switch chaining `r x y` and `r y b` to `r x b` by
transitivity). -/
theorem aux_exists_bottom (r : X → X → Prop)
    (hrefl : ∀ x, r x x)
    (hcomplete : ∀ x y, x ≠ y → r x y ∨ r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    (A : Finset X) (hA : A.Nonempty) :
    ∃ a ∈ A, ∀ x ∈ A, r x a := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton b =>
    -- base case: the singleton's element is a bottom by reflexivity
    refine ⟨b, Finset.mem_singleton_self b, ?_⟩
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact hrefl x
  | cons b s hbs hs ih =>
    -- the inductive hypothesis gives a bottom `y` of `s`; compare `b` and `y`
    obtain ⟨y, hymem, hy⟩ := ih
    by_cases hby : b = y
    · -- `b = y`: `y` stays a bottom; the added `b = y` is covered by reflexivity
      refine ⟨y, Finset.mem_cons_of_mem hymem, ?_⟩
      intro x hx
      rw [Finset.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hby]; exact hrefl y
      · exact hy x hx
    · rcases hcomplete b y hby with hby' | hyb'
      · -- `r b y`: `y` stays the bottom (`b` covered by this case)
        refine ⟨y, Finset.mem_cons_of_mem hymem, ?_⟩
        intro x hx
        rw [Finset.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hby'
        · exact hy x hx
      · -- `r y b`: `b` becomes the new bottom; each `x ∈ s` chains `r x y` and `r y b`
        refine ⟨b, Finset.mem_cons_self b s, ?_⟩
        intro x hx
        rw [Finset.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hrefl x
        · exact htrans x y b (hy x hx) hyb'

/-- **Lemma** (Lecture 2, pp. 13–14). Every **nonempty finite** subset `A ⊆ X` has a
`≿`-minimal element and (similarly) a `≿`-maximal element: there is an `a ∈ A` at most
as preferred as every element of `A`, and an `a ∈ A` at least as preferred as every
element of `A`.

The book proves the minimal case by induction on `|A|` (base case a singleton, by
reflexivity; inductive step by transitivity, with completeness making the two cases
exhaustive) and asserts the maximal case "similarly". Nonemptiness of `A` is the
inferred hypothesis [F1] (a minimal element cannot exist in the empty set; the book's
induction bottoms out at a singleton). `w` bundles the standing preference laws
(reflexivity, completeness, transitivity, ledger `L01-D2`); no typeclass on `X`. -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.exists_isMinimalIn_and_isMaximalIn
    (w : WeakPreference X) (A : Finset X) (hA : A.Nonempty) :
    (∃ a : X, w.IsMinimalIn A a) ∧ (∃ a : X, w.IsMaximalIn A a) := by
  refine ⟨?_, ?_⟩
  · -- minimal: bottom under `≿` itself — the aux lemma on `w.rel`
    obtain ⟨a, ha, hbot⟩ := aux_exists_bottom w.rel w.refl w.complete w.trans A hA
    exact ⟨a, ha, hbot⟩
  · -- maximal: bottom under the flipped relation `fun x y => y ≿ x`, i.e. a top under `≿`
    obtain ⟨a, ha, htop⟩ :=
      aux_exists_bottom (fun x y => w.rel y x) w.refl
        (fun x y hxy => (w.complete x y hxy).symm)
        (fun x y z hxy hyz => w.trans z y x hyz hxy) A hA
    exact ⟨a, ha, htop⟩

/-!
## Claim — existence of a natural-number-valued representation on a finite set (Lecture 2, p. 14)

In the section *"Existence of a Utility Representation"* (Lecture 2, printed p. 14),
immediately after the minimal-element Lemma, Rubinstein states (unnumbered) the
existence Claim:

> *"If `≿` is a preference relation on a finite set `X`, then `≿` has a utility
> representation whose values are natural numbers."*

The book proves it by an "elimination by layers" construction: `X₁` = the elements
minimal in `X`; inductively `Xₖ₊₁` = the elements minimal in `X − X₁ − ⋯ − Xₖ`; the
process terminates because `X` is finite; `U(x) = k` where `x ∈ Xₖ`. Verification
uses that a strictly-preferred element is eliminated at a strictly later step
(so `a ≻ b ⇒ U(a) > U(b)`) and an indifferent one at the same step
(`a ∼ b ⇒ U(a) = U(b)`).

### Modeling decisions

**The conclusion is existential — never a laundered hypothesis (extractor's item type;
CLAUDE.md §2.5).** The existence of the representing function `U` is what the Claim
*asserts and the proof establishes*; it sits in the conclusion (`∃ …`), not among the
hypotheses. The only external inputs are: `X` finite, and `≿` a preference relation.

**"Values are natural numbers" — rendered by reusing `Represents` on an ℕ-valued `U`
cast into `ℝ` (extractor flag [2], resolved here).** The book's `Represents` (`L02-D1`)
is defined for `U : X → ℝ`; this Claim strengthens the conclusion to a *natural-number*
representative. The two faithful readings are (a) `∃ U : X → ℕ` with `x ≿ y ↔ U x ≥ U y`
(`≥` on ℕ), and (b) `∃ N : X → ℕ, Represents ≿ (fun x => (N x : ℝ))` — a `Represents`
witness (the L02-D1 notion, `≥` on ℝ) that happens to be ℕ-valued. We choose **(b)**:
it *reuses* the existing `Represents` predicate (CLAUDE.md §2.1) and renders "a utility
representation whose values are natural numbers" most literally — the very
`Represents`-of-`L02-D1` notion, with the range constrained to `ℕ`. The two readings
are mathematically identical: `Nat.cast_le` makes `(N x : ℝ) ≥ (N y : ℝ)` iff
`N x ≥ N y`, so (b) is exactly as strong as (a) — the ℕ-valued strengthening is
preserved, not dropped, and no drift enters either way.

**"Finite set `X`" = `[Finite X]` (extractor hypothesis 2).** The book's finiteness is
on the whole carrier `X`. It is rendered `[Finite X]` — pure `Prop`-level finiteness —
matching the project convention for the book's "finite set `X`" (`PS1-P4`, `PS1-P5`,
ledger `L01`), chosen over `[Fintype X]` (which would add a computable enumeration the
book does not ask for). `[Finite X]` adds exactly finiteness; it is a genuine premise
of this Claim, not a smuggled instance.

**No nonemptiness of `X` (extractor flag [1]).** The book assumes only "finite"; the
Claim holds trivially when `X = ∅` (the empty function represents the empty preference),
so **no** `Nonempty X` hypothesis is added (that would strengthen the Claim). The
minimal-element Lemma's own nonemptiness is on its *subset* `A`, generated internally by
the construction, never assumed of `X`.

**One-directional (extractor flag [4]).** "If finite then has an ℕ-valued
representation" — the existential conclusion, not a biconditional; the book claims no
converse.

**Standing preference structure.** `≿` is Lecture 1's `WeakPreference X`, bundling
reflexivity + completeness-on-distinct + transitivity as the standing meaning of
"preference relation" (`L01-D2`), on which all of Lecture 2 rests — not extra
hypotheses invented here. No typeclass on `X` beyond the book's `[Finite X]`.
-/

/-- **Claim** (Lecture 2, p. 14). If `X` is **finite**, then every preference relation
`w` (`w.rel` is the book's `≿`) has a utility representation whose values are **natural
numbers**: there exists `N : X → ℕ` such that the real-valued function `x ↦ (N x : ℝ)`
represents `w`, i.e. for all `x, y`, `x ≿ y ⟺ N x ≥ N y`.

The natural-number range is rendered by reusing `Represents` (`L02-D1`) on the
`ℕ → ℝ` cast of `N`; by `Nat.cast_le` this is exactly the ℕ-order condition
`x ≿ y ⟺ N x ≥ N y`, so the book's "values are natural numbers" strengthening is kept.

The book proves it by the "elimination by layers" construction (`U(x) = k` iff `x` is
minimal in `X − X₁ − ⋯ − X_{k-1}`), terminating because `X` is finite, using the
minimal-element Lemma (`WeakPreference.exists_isMinimalIn_and_isMaximalIn`) at each
step. Only `[Finite X]` and the standing preference laws are inputs; the representing
function is produced, not assumed (its existence is the conclusion, CLAUDE.md §2.5). -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.exists_natValued_representation
    [Finite X] (w : WeakPreference X) :
    ∃ N : X → ℕ, Represents w (fun x => (N x : ℝ)) := by
  classical
  -- The construction: quotient `X` by indifference to land in a finite linear order,
  -- then order-embed that into `ℕ`. This yields the book's ℕ-valued rank without the
  -- book's explicit "layer-by-layer elimination", using only the standing preference
  -- laws (`refl`/`complete`/`trans`) and `[Finite X]` — nothing later than this Claim.
  --
  -- Orientation (load-bearing for faithfulness — more-preferred ⟹ larger value): the
  -- local `≤` is the **flip** of `≿`, `a ≤ b := w.rel b a`, so that the resulting rank
  -- is monotone in preference (`x ≿ y ⟺ N x ≥ N y`, the book's direction), not reversed.
  letI : Preorder X :=
    { le := fun a b => w.rel b a
      le_refl := fun a => w.refl a
      le_trans := fun a b c hab hbc => w.trans c b a hbc hab }
  -- Totality of the local `≤` from reflexivity + completeness-on-distinct pairs.
  haveI : @Std.Total X (· ≤ ·) := by
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · subst hab; exact Or.inl (le_refl a)
    · rcases w.complete a b hab with h | h
      · exact Or.inr h
      · exact Or.inl h
  -- The indifference quotient `Antisymmetrization X (· ≤ ·)` is finite (a quotient of
  -- the finite `X`), and with totality it is a `LinearOrder`.
  haveI : Finite (Antisymmetrization X (· ≤ ·)) :=
    Finite.of_surjective (toAntisymmetrization (· ≤ ·)) Quot.mk_surjective
  -- A finite linear order order-embeds into `ℕ`; compose to rank `X` by preference.
  obtain ⟨g⟩ := nonempty_orderEmbedding_of_finite_infinite (Antisymmetrization X (· ≤ ·)) ℕ
  refine ⟨fun x => g (toAntisymmetrization (· ≤ ·) x), ?_⟩
  intro x y
  -- Chain: `x ≿ y ⟺ N y ≤ N x ⟺ ⟦y⟧ ≤ ⟦x⟧ ⟺ y ≤ x`, and `y ≤ x` is definitionally
  -- `w.rel x y` (the flip), closing the biconditional by `rfl`.
  simp only [ge_iff_le, Nat.cast_le]
  rw [g.map_rel_iff, toAntisymmetrization_le_toAntisymmetrization_iff]
  rfl

/-!
## Claim — a utility representation with range `(0,1)` on a countable set (Lecture 2, pp. 14–15)

In the section *"Existence of a Utility Representation"* (Lecture 2, printed pp. 14–15),
immediately after the finite ℕ-valued Claim, Rubinstein states (unnumbered) the
countable existence Claim:

> *"If `X` is countable, then any preference relation on `X` has a utility
> representation with a range `(0,1)`."*

The book proves it by induction along an enumeration `{xₙ}` of `X`: `U(x₁) = 1/2`; at
step `n`, if `xₙ ∼ x_k` for some earlier `k` set `U(xₙ) = U(x_k)`, else pick `U(xₙ)`
strictly between `{U(x_k) | x_k ≺ xₙ} ∪ {0}` and `{U(x_k) | xₙ ≺ x_k} ∪ {1}` (nonempty,
and by transitivity every element of the first is below every element of the second),
so every value lands in `(0,1)`; extend to all of `X` by taking `n = max{k, l}` for
`x = x_k`, `y = x_l`.

### Modeling decisions

**The conclusion is existential — never a laundered hypothesis (extractor's item type;
CLAUDE.md §2.5).** The existence of the representing function `U` *and* the fact that its
range lies in `(0,1)` are what the Claim *asserts and the proof establishes*; both sit in
the conclusion (`∃ U, Represents w U ∧ ∀ x, U x ∈ (0,1)`), not among the hypotheses. The
only external inputs are: `X` countable, and `≿` a preference relation.

**"`X` countable" = `[Countable X]` (extractor flag 1, resolved reading (a)).** The book's
Claim reads plainly *"If `X` is countable"*, with **no** "infinite" qualifier. The
parenthetical just before it *defines* only the countably-infinite case (a one-to-one map
from ℕ *onto* `X`, i.e. an enumeration), but the finite case is already covered by the
preceding ℕ-valued Claim, and the proof here is an enumeration argument **agnostic to
whether the list terminates**. So "countable" is taken in its standard modern sense —
**finite or countably infinite** — and rendered `[Countable X]` (Mathlib `Countable X` :=
`∃ f : X → ℕ, Injective f`). This is the faithful, most general reading: it genuinely
subsumes the finite case (`Finite.to_countable`), matching the Claim's own wording, and
includes `X = ∅` (the empty type is `Countable`). `[Countable X]` bundles **exactly** that
injectivity — pure `Prop`-level, no order / decidability / nonemptiness — so, like
`[Finite X]` on the previous Claim, it adds nothing beyond the book's stated condition
(the resolution of extractor flag 1, reading (a)).

**Range `(0,1)` = `Set.Ioo (0:ℝ) 1`, the strict open interval (extractor flag 3).** The
book writes range `(0,1)` — the **open** interval, with `0` and `1` appended to the
lower/upper sets precisely so every chosen value is *strictly* between them. Rendered
`U x ∈ Set.Ioo (0:ℝ) 1`, which unfolds definitionally to `0 < U x ∧ U x < 1` (strict on
both ends). Not weakened to `[0,1]`, `Set.Icc`, or a half-open interval.

**No nonemptiness of `X` (extractor flag 2).** The book assumes only "countable"; the
Claim holds trivially when `X = ∅` (the empty function represents the empty preference and
its range is vacuously in `(0,1)`), so **no** `Nonempty X` hypothesis is added. The
enumeration's `x₁` (and `U(x₁)=1/2`) is a *proof* convenience, not a hypothesis of the
Claim — importing it into the signature would silently strengthen the Claim (CLAUDE.md
§2.5, red line 4).

**One-directional (extractor).** "If countable then a representation with range `(0,1)`
exists" — the existential conclusion, not a biconditional; the book claims no converse
(countability is not asserted necessary).

**Standing preference structure.** `≿` is Lecture 1's `WeakPreference X`, bundling
reflexivity + completeness-on-distinct + transitivity as the standing meaning of
"preference relation" (`L01-D2`), on which all of Lecture 2 rests — not extra hypotheses
invented here. No typeclass on `X` beyond the book's `[Countable X]`.
-/

/-- **Claim** (Lecture 2, pp. 14–15). If `X` is **countable**, then every preference
relation `w` (`w.rel` is the book's `≿`) has a utility representation whose **range lies
in the open interval `(0,1)`**: there exists `U : X → ℝ` that represents `w` (i.e. for all
`x, y`, `x ≿ y ⟺ U x ≥ U y`) with `0 < U x < 1` for every `x`.

"Countable" is taken in its standard sense — *finite or countably infinite* — matching the
Claim's own wording *"If `X` is countable"* (no "infinite" qualifier; the finite case is
subsumed via `Finite.to_countable`, and `X = ∅` is included). The range condition
`U x ∈ Set.Ioo (0:ℝ) 1` is the strict open interval `0 < U x < 1`, faithful to the book's
range `(0,1)`.

The book proves it by induction along an enumeration `{xₙ}` of `X` (`U(x₁) = 1/2`; at each
later step reuse an indifferent earlier value or interpolate strictly between the
already-assigned worse values together with `0` and the better values together with `1`,
which by transitivity is possible and keeps every value in `(0,1)`; conclude on arbitrary
`x = x_k`, `y = x_l` at `n = max{k, l}`). Only `[Countable X]` and the standing preference
laws are inputs; the representing function and its range bound are produced, not assumed
(their existence is the conclusion, CLAUDE.md §2.5). -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.exists_representation_range_Ioo
    [Countable X] (w : WeakPreference X) :
    ∃ U : X → ℝ, Represents w U ∧ ∀ x : X, U x ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  -- The construction: quotient `X` by indifference to land in a *countable linear
  -- order*, embed that into ℝ (a nontrivial dense order) by the Debreu / back-and-
  -- forth theorem, then squash all of ℝ strictly-monotonically into `(0,1)`. This
  -- reaches the book's `(0,1)`-valued representation without the book's explicit
  -- interpolation-along-an-enumeration, using only the standing preference laws
  -- (`refl`/`complete`/`trans`) and `[Countable X]` — nothing later than this Claim.
  --
  -- Orientation (load-bearing for faithfulness — more-preferred ⟹ larger value): the
  -- local `≤` is the **flip** of `≿`, `a ≤ b := w.rel b a`, so that the resulting
  -- value is monotone in preference (`x ≿ y ⟺ U x ≥ U y`, the book's direction), as
  -- in the sibling `exists_natValued_representation`.
  letI : Preorder X :=
    { le := fun a b => w.rel b a
      le_refl := fun a => w.refl a
      le_trans := fun a b c hab hbc => w.trans c b a hbc hab }
  -- Totality of the local `≤` from reflexivity + completeness-on-distinct pairs.
  haveI : @Std.Total X (· ≤ ·) := by
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · subst hab; exact Or.inl (le_refl a)
    · rcases w.complete a b hab with h | h
      · exact Or.inr h
      · exact Or.inl h
  -- The indifference quotient `Antisymmetrization X (· ≤ ·)` is countable (a quotient
  -- of the countable `X`), and with totality (+ classical decidability) a `LinearOrder`.
  haveI : Countable (Antisymmetrization X (· ≤ ·)) :=
    Function.Surjective.countable (f := toAntisymmetrization (· ≤ ·)) Quot.mk_surjective
  -- A countable linear order order-embeds into ℝ (dense, nontrivial): the Debreu
  -- embedding. Compose to place each preference class at a real number.
  obtain ⟨g⟩ := Order.embedding_from_countable_to_dense
    (α := Antisymmetrization X (· ≤ ·)) (β := ℝ)
  -- `V` is a real-valued representation whose range is all of ℝ; the interval squash
  -- comes next. `Represents w V` closes as in the sibling: `g.le_iff_le` then
  -- `toAntisymmetrization_le_…` reduce `V y ≤ V x` to `y ≤ x`, defeq `w.rel x y` (flip).
  set V : X → ℝ := fun x => g (toAntisymmetrization (· ≤ ·) x) with hV_def
  have hV : Represents w V := by
    intro x y
    show w.rel x y ↔ V x ≥ V y
    rw [hV_def]
    simp only [ge_iff_le]
    rw [g.le_iff_le, toAntisymmetrization_le_toAntisymmetrization_iff]
    rfl
  -- The strictly increasing squash `f : ℝ → ℝ`, `t ↦ ((orderIso t) + 1) / 2`, carrying
  -- all of ℝ into `(0,1)`: `orderIsoIooNegOneOne` lands in `(-1,1)`, the affine
  -- `t ↦ (t+1)/2` shifts `(-1,1)` to `(0,1)`. `StrictMono`, so it preserves the
  -- representation via `represents_comp_strictMono` (the Claim of p. 13).
  set f : ℝ → ℝ := fun t => ((orderIsoIooNegOneOne ℝ t : ℝ) + 1) / 2 with hf_def
  have hf : StrictMono f := by
    have h1 : StrictMono (fun t : ℝ => (orderIsoIooNegOneOne ℝ t : ℝ)) := by
      intro a b hab
      exact_mod_cast (orderIsoIooNegOneOne ℝ).strictMono hab
    intro a b hab
    rw [hf_def]
    simp only
    have := h1 hab
    simp only at this
    linarith
  -- `U := f ∘ V` represents `w` (strict-mono transform of a representation) and lands
  -- in `(0,1)` (from the strict `Set.Ioo (-1) 1` membership of `orderIso (V x)`).
  refine ⟨f ∘ V, represents_comp_strictMono w V f hV hf, ?_⟩
  intro x
  rw [Function.comp_apply, hf_def]
  simp only
  have hmem := (orderIsoIooNegOneOne ℝ (V x)).2
  simp only [Set.mem_Ioo] at hmem ⊢
  constructor <;> linarith [hmem.1, hmem.2]

end Rubinstein.Lecture02
