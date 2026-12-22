/-
Lecture 3 — Choice.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes Lecture 3's core concept, *choice* — the modeling of agent
behaviour as a response to a choice problem. So far it contains:

* **page 23 (PDF p. 33), § "Choice Functions"** — the ambient data of the lecture:
  the *grand set* `X`, a *choice problem* (a nonempty subset of `X`), and a
  *context* `(X, D)` (`IsChoiceProblem` and `Context`).
* **page 24 (PDF p. 34), § "Choice Functions"** — the *choice function* `C` for a
  context: a total, single-valued selector on the domain `D` with `C(A) ∈ A`
  (`ChoiceFunction`).
* **page 25 (PDF p. 35), § "Rational Choice Functions"** — the *rational (induced)
  choice function* `C≽`: the choice function that, under a fixed preference relation
  `≽` and the book's well-definedness assumption, selects from each `A ∈ D` the
  `≽`-best element (`WeakPreference.IsBestIn`, `inducedChoiceFunction`).
* **page 27 (PDF p. 37), § "Rationalizing"** — a choice function `C` *can be
  rationalized* when some preference relation induces it: there is a `≽` on `X` with
  `C = C≽` on all of `D` (`ChoiceFunction.IsRationalizable`); **Condition α**
  (contraction consistency, `ChoiceFunction.SatisfiesConditionAlpha`); and the Claim
  that every induced `C≽` satisfies it (`inducedChoiceFunction_satisfiesConditionAlpha`).
* **page 28 (PDF p. 38), § "Rationalizing"** — the first Proposition: Condition α
  together with a domain rich enough to contain every nonempty subset of size ≤ 3 is
  *sufficient* for rationalizability (`rationalizable_of_conditionAlpha_of_small_subsets`).

Import narrowly (CLAUDE.md §3.4): add the specific `Mathlib.*` modules each item
needs — never a bare `import Mathlib`. The rational choice function reuses Lecture 1's
preference relation `≽`, so this file imports `Rubinstein.Lecture01.Preferences` (a
later lecture importing an earlier one — an allowed one-way edge, CLAUDE.md §3.3).
-/

import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Rubinstein.Lecture01.Preferences
import Rubinstein.Lecture01.OrderExtension

namespace Rubinstein.Lecture03

open Rubinstein.Lecture01

/-!
## The context `(X, D)` (Lecture 3, p. 23 — § "Choice Functions")

The book fixes three linked notions:

1. **Grand set.** A set `X` of all possible alternatives.
2. **Choice problem.** *"A choice problem is a nonempty subset of `X`."*
3. **Context.** *"we allow the agent's behavior to be defined only on a restricted
   set `D` of subsets of `X`. We will refer to a pair `(X, D)` as a context."*

This is a *definition* — it fixes data, with no proposition to prove.

### Modeling decisions

**Grand set as the type parameter.** The pair `(X, D)` is rendered with the grand
set `X` as the *type parameter* of `Context X` and the admissible domain `D` as its
sole data field. Bundling a carrier `Type` as a structure field is universe-hostile
and idiomatically unheard of; `Context X` = "a context over grand set `X`" is the
faithful and standard rendering of the pair. The book imposes **no** structure on
`X` (not finiteness, not nonemptiness) — so `X : Type*` carries no typeclass and no
`[Nonempty X]`.

**Domain as `Set (Set X)`.** `D` is rendered as `domain : Set (Set X)`, literally
"a set of subsets of `X`", matching the book's exact words. The choice-problem
notion is kept as the native predicate `IsChoiceProblem A := A.Nonempty` on
`Set X` (rather than reusing the `Lecture01.Menus.Menu` nonempty-subset *subtype*)
precisely so `D` stays literally a set of subsets; this also avoids importing the
Kannai–Peleg-specific `Menus.lean` into Lecture 3 for a one-line alias. This item
uses **no** preference relation, so it does not depend on Lecture 1 at all.

**Members of `D` are choice problems (the nonemptiness reading).** The book defines
a choice problem as a *nonempty* subset, then says the agent's behaviour is defined
on a restricted set `D` of these choice problems ("not all choice problems are
relevant"). Accordingly each `A ∈ D` is a choice problem, i.e. nonempty — the field
`domain_isChoiceProblem`. All three of the book's own examples (the `2ᴺ − 1`
nonempty subsets; the `s`-containing subsets; the size-2 sets) consist solely of
nonempty sets. (The book's own phrase "a restricted set `D` of subsets of `X`" drops
the qualifier, and one page later it re-invokes "every nonempty set `A ∈ D`"; the
faithful reading taken here bakes nonemptiness into the domain. Recorded as a
resolved reading in ledger `L03-D1`.)

**What is deliberately NOT imposed** (adding any would silently strengthen the
definition — CLAUDE.md §2.5): `D` is **not** required to be nonempty (at least one
admissible problem), and `D` carries **no** closure/coverage condition — it need not
be union-closed, intersection-closed, nor contain all small subsets. `D` may be any
restricted subcollection. Those conditions are extra hypotheses imposed only by later
results, never at this definitional level.
-/

/-- A *choice problem* on the grand set `X` is a **nonempty** subset of `X`
(Lecture 3, p. 23). This is the book's named notion: a choice problem is the set of
available alternatives the agent must choose from, and a choice is well-posed only
when the set is nonempty. -/
def IsChoiceProblem {X : Type*} (A : Set X) : Prop := A.Nonempty

/-- A *context* `(X, D)` on the grand set `X` (Lecture 3, p. 23): an admissible
`domain` `D`, a set of subsets of `X`, each of which is a choice problem (nonempty).
`D` is the collection of choice problems on which the agent's behaviour is defined;
it may be any restricted subcollection (no closure or coverage condition, and `D`
itself need not be nonempty). -/
structure Context (X : Type*) where
  /-- The admissible domain `D`: the collection of choice problems (subsets of `X`)
  on which the agent's behaviour is defined. -/
  domain : Set (Set X)
  /-- Every admissible problem is a choice problem, i.e. nonempty. -/
  domain_isChoiceProblem : ∀ A ∈ domain, IsChoiceProblem A

/-!
## The choice function `C` (Lecture 3, p. 24 — § "Choice Functions")

*"Formally, given a context `(X, D)`, a choice function `C` assigns to each set
`A ∈ D` a unique element of `A` with the interpretation that `C(A)` is the element
chosen from the set `A`."*

A choice function is the *preference-free* primitive of the lecture: a description of
behaviour as a selector, with **no** preference relation involved. The preference `≽`
enters only with the induced / rational choice function `C≽` (a later item), never
here.

### Modeling decisions

**Over a `Context`.** A `ChoiceFunction` is defined for a fixed context
`ctx : Context X` (L03-D1), reusing the grand set `X` and the admissible domain
`D = ctx.domain`. Every `A ∈ D` is nonempty (`ctx.domain_isChoiceProblem`), which is
exactly what makes the defining condition `C(A) ∈ A` satisfiable, so nonemptiness is
**inherited** from the context and never re-imposed here.

**Total and single-valued on `D`.** The book has `C` assign an element to *each*
`A ∈ D` (total on the domain), and that element is *a unique element of `A`* — read
as **single-valued** (exactly one definite member of `A`). So the map is an ordinary
function `choose`, total on `D` and valued in `X`. Totality on `D` is rendered by the
dependent domain `(A : Set X) → A ∈ ctx.domain → X` — an element for every member of
`D`, mirroring the book's "each set `A ∈ D`" and the existing
`domain_isChoiceProblem : ∀ A ∈ domain, …` shape; a partial selector would be a
silent weakening. Because `A ∈ ctx.domain` is a `Prop`, proof irrelevance makes
`choose A` independent of the membership witness (well-defined on `A` alone).

**"unique element" = single-valued, not "the optimum".** The word "unique" is
load-bearing: it means `C` returns one definite element (the book's questionnaire
gloss forbids "either `a` or `b`", a lottery, or "I don't know"), **not** that `A`
has a unique element with a special (e.g. maximal) property. That stronger reading
belongs to the *rational* choice function `C≽` (a later item) and is deliberately
NOT part of this definition.

**Defining condition as a field.** The single condition `C(A) ∈ A` is the field
`choose_mem`; it is constitutive of *being* a choice function (the book's "element of
`A`"), not a separate result — so a `structure` bundling `choose` with `choose_mem`
faithfully renders "an object `C` that is a choice function", matching the style of
`Context`.
-/

/-- A *choice function* `C` for a context `(X, D)` (Lecture 3, p. 24): to **each**
admissible choice problem `A ∈ D = ctx.domain` it assigns a single element
`choose A hA : X` — the element chosen from `A` — subject to the one defining
condition `choose A hA ∈ A`. It is the preference-free selector primitive of the
lecture (no preference relation involved). Nonemptiness of each `A ∈ D`, which makes
the condition satisfiable, is inherited from `ctx.domain_isChoiceProblem` and is not
re-imposed. -/
structure ChoiceFunction {X : Type*} (ctx : Context X) where
  /-- The selection map: to each admissible problem `A ∈ D` (membership witness `hA`)
  it assigns the chosen element `choose A hA` of `X`. Total on `D` and single-valued;
  by proof irrelevance on `hA : A ∈ ctx.domain` it depends only on `A`. -/
  choose : (A : Set X) → A ∈ ctx.domain → X
  /-- The defining condition: the chosen element belongs to the problem it is chosen
  from — `C(A) ∈ A`. -/
  choose_mem : ∀ (A : Set X) (hA : A ∈ ctx.domain), choose A hA ∈ A

/-!
## The rational (induced) choice function `C≽` (Lecture 3, p. 25 — § "Rational Choice Functions")

*"Formally, the rational economic agent has in mind a preference relation `≽` on the
set `X` and, given any choice problem `A` in `D`, he chooses an element in `A` that
is `≽`-optimal. Assuming that it is well-defined, we define the induced choice
function `C≽` as the function that assigns to every nonempty set `A ∈ D` the
`≽`-best element in `A`. … the preferences are fixed, that is, they are independent
of the choice set being considered."*

This is a *definition*: given a context `(X, D)` and a fixed preference relation `≽`,
it constructs a `ChoiceFunction` (L03-D2) — the *rational* choice function `C≽`, one
derived from maximizing `≽`. The preference `≽` is the Lecture-1 Definition-2 notion
(`WeakPreference`: reflexivity + completeness-on-distinct + transitivity, ledger
`L01-D2`); it is **not** strengthened to an "ordering" (complete/asymmetric/transitive)
— the book uses the plain "preference relation `≽`" at this definition, and the
stricter "ordering" appears only in the *separate* second-best-choice example on
p. 27.

### The `≽`-best element of a set

For a set `A` and `a ∈ A`, `a` is the book's **`≽`-best (`≽`-optimal) element** of `A`
when `a ≽ x` for every `x ∈ A` (the characterization confirmed on p. 27: `C(B) ≽ x`
for all `x ∈ B`). This is `WeakPreference.IsBestIn` below.

### Modeling decisions

**`≽`-best over a `Set`, not a `Finset` — why a fresh predicate.** L03 choice problems
`A ∈ D = ctx.domain` are arbitrary subsets `A : Set X` (`Context.domain : Set (Set X)`),
and the book imposes **no** finiteness on `X` or `A` here. The project already has
`Rubinstein.Lecture01.WeakPreference.IsMaximalIn` (in `Lecture02/Utility.lean`), the
*same* predicate `a ∈ A ∧ ∀ x ∈ A, w.rel a x` — but over `A : Finset X`, the carrier
appropriate to Lecture 2's finite-set Lemma. Reusing it here would force each `A`
finite, silently strengthening the definition (CLAUDE.md §7 red line 6). So `IsBestIn`
is the faithful `Set`-carrier analogue, reusing none of the Lecture-2 finite machinery
and imposing no typeclass on `X`. (On the coercion `↑A : Set X` of a `Finset` the two
agree, `IsMaximalIn w A a ↔ IsBestIn w ↑A a`, but `Finset X` and `Set X` are genuinely
different carriers.)

**Well-definedness as a genuine side condition, not a strengthening of `≽`.** The book
writes *"Assuming that it is well-defined"*, and (p. 27) `C≽` is *"defined on a set of
subsets of `X` that have a single most preferred element"*. This is read as
**existence + uniqueness** of the `≽`-best element for every `A ∈ D`:

* *existence* — an infinite `A`, or one with no maximum, may have **no** `≽`-best
  element (e.g. `ℕ` under `≥`), so it is genuinely needed;
* *uniqueness* — a plain `≽` allows indifference, so a nonempty `A` can have several
  `≽`-best elements (ties); a choice function must return **one**, and the definite
  article "**the** `≽`-best element" plus "**single** most preferred element" pin it.

Encoded as the hypothesis `hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a`. It is a
**genuine external input** — a property of the pair `(≽, D)` that is **not** determined
by `≽` being a preference relation (existence fails for `ℕ` under `≥`; uniqueness fails
under total indifference), hence **not** hypothesis laundering: it is exactly the
book's stated side condition (and a `def` has no conclusion to launder anyway).
Crucially, uniqueness is carried **here**, as a well-definedness assumption on
`(≽, D)`, and **not** by strengthening `≽` to be antisymmetric — the latter would be an
unfaithful DRIFT (the book keeps the plain preference relation, ledger `L01-D2`). The
`∀ A ∈ ctx.domain` quantifier ranges only over nonempty `A` (every member of
`ctx.domain` is a choice problem, hence nonempty, `Context.domain_isChoiceProblem`),
matching the book's "every nonempty set `A ∈ D`".

**`C≽` is canonically determined by `≽`.** The construction reads off *the* unique best
element: uniqueness in `hwd` guarantees the value does not depend on the classical
witness (there is exactly one `≽`-best element). Its membership `C≽(A) ∈ A` is the
field `choose_mem`, witnessed by `hwd`. Producing the witness uses the classical choice
principle, so the definition is `noncomputable` — a proof-internal use of
`Classical.choice` (recorded only in `#print axioms`), **not** a typeclass on `X`.
-/

/-- The **`≽`-best (`≽`-optimal) element of a set** (Lecture 3, p. 25 — § "Rational
Choice Functions"; characterization confirmed p. 27: `C(B) ≽ x` for all `x ∈ B`). `a`
is the `≽`-best element of `A` under the preference `w` (`w.rel` is the book's `≽`)
when `a ∈ A` and `a` is at least as preferred as every element of `A` — `a ≽ x` for
all `x ∈ A`.

This is the `Set`-carrier analogue of `WeakPreference.IsMaximalIn` (`Lecture02/Utility.lean`;
the same `a ∈ A ∧ ∀ x ∈ A, w.rel a x`, but over a `Finset X`): L03 choice problems
`A ∈ D` are arbitrary subsets `A : Set X`, with no finiteness imposed, so the `Set`
form is required. No typeclass on `X`; stated with the weak relation `≽`, exactly as
the book writes it. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsBestIn {X : Type*}
    (w : WeakPreference X) (A : Set X) (a : X) : Prop :=
  a ∈ A ∧ ∀ x ∈ A, w.rel a x

/-- **The induced (rational) choice function `C≽`** (Lecture 3, p. 25, § "Rational
Choice Functions"). Given a context `(X, D)` and a fixed preference relation `≽`
(`w : WeakPreference X`), and *assuming it is well-defined* — every choice problem
`A ∈ D` has a **unique** `≽`-best element (`hwd`) — `C≽` is the `ChoiceFunction`
(L03-D2) that assigns to each `A ∈ D` the `≽`-best element of `A`.

`≽` is fixed, independent of the choice set `A` (the book's standing remark:
preferences are shaped before feasibility is recognized). The well-definedness
hypothesis `hwd` is the book's "Assuming that it is well-defined": a genuine side
condition on the pair `(≽, D)`, not a strengthening of `≽` (uniqueness is carried by
`hwd`, not by antisymmetry). See the section docstring above for the full modeling
rationale (`≽`-best over `Set`; existence + uniqueness; `noncomputable` via
`Classical.choice`). -/
noncomputable def inducedChoiceFunction {X : Type*}
    (ctx : Context X) (w : WeakPreference X)
    (hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a) : ChoiceFunction ctx where
  choose A hA := (hwd A hA).exists.choose
  choose_mem A hA := (hwd A hA).exists.choose_spec.1

/-!
## Rationalizable choice functions (Lecture 3, p. 27 — § "Rationalizing")

*"Accordingly, we will say that a choice function `C` can be rationalized if there is a
preference relation `≽` on `X` so that `C = C≽` (i.e., `C(A) = C≽(A)` for any `A` in the
domain of `C`)."*

Rationalizability is a **property of a choice function** `C` for a context `(X, D)`: the
behaviour recorded by `C` can be described *as if* the agent maximizes some preference.
It holds exactly when some preference relation `≽` on `X` induces `C` — the rational
choice function `C≽` (L03-D3) coincides with `C` on every problem in the domain.

### Modeling decisions

**The existential witness bundles `(≽, hwd)`, not `≽` alone.** The rational choice
function `C≽ = inducedChoiceFunction ctx w hwd` (L03-D3) is only defined *given* the
well-definedness data `hwd` — every `A ∈ D` has a unique `≽`-best element. This is the
book's own proviso: `C≽` is *"defined on a set of subsets of `X` that have a single most
preferred element"* (p. 27). For the equation `C = C≽` to hold on all of `dom(C) = D`,
that proviso must hold throughout `D`. So the existential ranges over pairs `(w, hwd)` —
a preference `≽` together with the proof that its `C≽` is well-defined on `D`. This
bundling is the book's meaning, **not** a strengthening: it is exactly the parenthetical
"defined on … a single most preferred element", and quantifying the proof `hwd` inside
the `∃` makes `C≽` the caller-supplied witness it already is in L03-D3 (well-definedness
is asserted-to-exist here, not laundered in as a caller hypothesis of the property).

**`C = C≽` = pointwise agreement on `D`.** The book spells the equality out —
*"`C(A) = C≽(A)` for any `A` in the domain of `C`"* — so it is rendered as the explicit
`∀ A ∈ D, C(A) = C≽(A)` rather than raw structure equality of the two `ChoiceFunction`s.
Both `C` and `C≽` are choice functions for the same `ctx`, so `dom(C) = dom(C≽) =
ctx.domain`, and agreement is checked on exactly the domain of `C`, as the book writes.

**A property, with no strengthening of `≽`.** The witness `≽` is the Lecture-1 weak
preference (`WeakPreference`, L01-D2), *not* an "ordering" (the complete/asymmetric/
transitive notion of the separate p. 27 second-best example). Uniqueness of the best
element is carried by `hwd`, never by antisymmetry on `≽`. No typeclass is imposed on
`X`. `IsRationalizable` is a `Prop`, so it needs no `noncomputable` marker even though
`C≽` does.
-/

/-- **A rationalizable choice function** — "`C` can be rationalized" (Lecture 3, p. 27,
§ "Rationalizing"). The choice function `C` for a context `(X, D)` is *rationalizable*
when there is a preference relation `≽` on `X` (`w : WeakPreference X`) such that:

* its rational choice function `C≽` is well-defined throughout `D` — every `A ∈ D` has a
  unique `≽`-best element (`hwd`); and
* `C` agrees with `C≽` on every problem — `C(A) = C≽(A)` for all `A ∈ D`,

i.e. `C = C≽`, the book's condition. `C≽` is the induced choice function of L03-D3
(`inducedChoiceFunction ctx w hwd`). The existential bundles `(≽, hwd)` because `C≽` is
only defined once its well-definedness proof is supplied; that proof is the book's own
proviso ("`C≽` defined on subsets with a single most preferred element"), not an extra
strengthening. `≽` is the weak preference of L01-D2, not an ordering; no typeclass on
`X`. See the section docstring for the full modeling rationale. -/
def ChoiceFunction.IsRationalizable {X : Type*} {ctx : Context X}
    (C : ChoiceFunction ctx) : Prop :=
  ∃ (w : WeakPreference X) (hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a),
    ∀ (A : Set X) (hA : A ∈ ctx.domain),
      C.choose A hA = (inducedChoiceFunction ctx w hwd).choose A hA

/-!
## Condition α (Lecture 3, p. 27 — § "Rationalizing")

*"We say that `C` satisfies condition α if for any two problems `A, B ∈ D`, if
`A ⊂ B` and `C(B) ∈ A`, then `C(A) = C(B)`."*

Condition α (contraction consistency) is a **property of a choice function** `C` for a
context `(X, D)`: shrinking a problem from `B` to any sub-problem `A` that still
contains the previously-chosen element `C(B)` never changes the choice. It is the
condition, identified in the surrounding "Rationalizing" text, under which a choice
function can be presented *as if* derived from maximizing a preference. Like a choice
function itself, condition α is **preference-free** — no preference relation `≽`
appears in it.

### Modeling decisions

**`A ⊂ B` — the literal proper-subset glyph.** The book writes `A ⊂ B`. Rubinstein's
intent here reads as the proper subset (the figure draws `A` strictly inside `B`; the
neighbouring second-best example uses `A = B ∖ {b}`), rendered literally by Lean's `⊂`
(`HasSSubset.SSubset` on `Set X`). The choice of glyph is **immaterial** to the
mathematics: the strict (`⊂`) and non-strict (`⊆`) readings define the **logically
equivalent** predicate, because the only extra pairs the `⊆` reading admits are those
with `A = B`, and on such a pair the side condition `C(B) ∈ A` is automatic
(`C(B) ∈ B = A`, by `choose_mem`) and the conclusion `C(A) = C(B)` is trivial (same
set, membership witness proof-irrelevant). The literal `⊂` is used as the lowest-risk,
glyph-exact transcription.

**The side condition `C(B) ∈ A`.** Condition α constrains only those shrinkings in
which the previously-chosen `C(B)` survives into the smaller problem `A`. This is an
explicit hypothesis of the inner implication, exactly as the book states it — not a
standing property. (`C(A) ∈ A` and `C(B) ∈ B` hold automatically via `choose_mem`.)

**A preference-free property; no strengthening.** Condition α is a `Prop`-valued
predicate on `C` (parallel to `IsRationalizable`), needing no `noncomputable` marker.
Both `A` and `B` must be admissible problems (`A, B ∈ D`), carried by the membership
witnesses `hA`, `hB`. No preference relation and no typeclass on `X` are introduced.
-/

/-- **Condition α** (Lecture 3, p. 27, § "Rationalizing"). The choice function `C` for
a context `(X, D)` *satisfies condition α* when, for any two admissible problems
`A, B ∈ D = ctx.domain` with `A ⊂ B`, if the element chosen from the larger problem
survives into the smaller one — `C(B) ∈ A` — then the smaller problem makes the same
choice: `C(A) = C(B)`.

This is the book's contraction-consistency condition, under which a choice function can
be rationalized. It is preference-free (no `≽`). Rubinstein's `A ⊂ B` is rendered by
the literal proper-subset `⊂`; the strict and non-strict (`⊆`) readings are logically
equivalent (the `A = B` case is vacuous — hypothesis automatic, conclusion trivial), so
the glyph is immaterial. No typeclass on `X`. See the section docstring above for the
full modeling rationale. -/
def ChoiceFunction.SatisfiesConditionAlpha {X : Type*} {ctx : Context X}
    (C : ChoiceFunction ctx) : Prop :=
  ∀ (A B : Set X) (hA : A ∈ ctx.domain) (hB : B ∈ ctx.domain),
    A ⊂ B → C.choose B hB ∈ A → C.choose A hA = C.choose B hB

/-!
## The rational choice function satisfies Condition α (Lecture 3, p. 27 — § "Rationalizing")

*"Note that if `≽` is a preference relation on `X`, then `C≽` (defined on a set of
subsets of `X` that have a single most preferred element) satisfies condition α: if
`C(B) ≽ x` for all `x ∈ B`, then it is also true that `C(B) ≽ x` for all `x ∈ A`."*

This is the book's Claim, stated in the running text immediately after the definition of
Condition α (L03-D5): every rational (induced) choice function satisfies Condition α. It
is the "a preference relation suffices" direction motivating the rationalizability
results — the induced choice function `C≽` of *any* preference relation is automatically
contraction-consistent.

### Modeling decisions

**Hypotheses = exactly `C≽`'s definitional inputs.** The claim is a one-way "if `≽` is a
preference relation, then `C≽` satisfies Condition α". Its hypotheses are precisely the
three inputs that L03-D3 (`inducedChoiceFunction`) already requires — the context
`(X, D)` (`ctx`), the preference relation `≽` (`w : WeakPreference X`, the L01-D2 weak
preference, **not** strengthened to the "ordering" of the neighbouring second-best
example), and the book's well-definedness proviso `hwd` (every `A ∈ D` has a **unique**
`≽`-best element — the parenthetical "defined on a set of subsets of `X` that have a
single most preferred element"). Nothing is added: no finiteness, no antisymmetry, no
closure on `D`, no typeclass on `X`.

**`hwd` is a genuine premise, not laundering.** `C≽ = inducedChoiceFunction ctx w hwd` is
only *defined* once `hwd` is supplied, so `hwd` must be a hypothesis of any statement
about `C≽`. It is the book's own "single most preferred element" proviso — a genuine
external input on the pair `(≽, D)` (existence of a `≽`-best element fails for `ℕ` under
`≥`; uniqueness fails under total indifference), not a result disguised as a premise.
The claim's content — that `C≽` satisfies Condition α — is entirely in the conclusion.
-/

/-- **The rational choice function satisfies Condition α** (Lecture 3, p. 27,
§ "Rationalizing"). For any context `(X, D)` and preference relation `≽`
(`w : WeakPreference X`) whose induced choice function is well-defined on `D` — every
`A ∈ D` has a unique `≽`-best element (`hwd`) — the induced (rational) choice function
`C≽ = inducedChoiceFunction ctx w hwd` (L03-D3) satisfies Condition α (L03-D5): shrinking
a problem to a sub-problem that still contains the chosen element never changes the
choice.

The hypotheses are exactly `C≽`'s definitional inputs `(ctx, w, hwd)` — nothing added
(no finiteness, no ordering/antisymmetry on `≽`, no typeclass on `X`); `≽` is the plain
weak preference of L01-D2, and `hwd` is the book's "single most preferred element"
proviso, a genuine external input, not a laundered premise. See the section docstring
above for the full modeling rationale. -/
theorem inducedChoiceFunction_satisfiesConditionAlpha {X : Type*}
    (ctx : Context X) (w : WeakPreference X)
    (hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a) :
    (inducedChoiceFunction ctx w hwd).SatisfiesConditionAlpha := by
  -- Book argument (p. 27): `C≽(B)` is `≽`-best in `B`; as `A ⊆ B` it is `≽`-best in
  -- `A`; but `A` has a *unique* `≽`-best element (`hwd`) and `C≽(A)` is one, so they
  -- coincide. Uses none of `w.refl`/`w.complete`/`w.trans` — matching the book.
  intro A B hA hB hAB hmem
  -- `C≽(B)` is the `≽`-best element of `B` (the classical witness of `hwd B hB`).
  have best_B : w.IsBestIn B ((inducedChoiceFunction ctx w hwd).choose B hB) :=
    (hwd B hB).exists.choose_spec
  -- Since `A ⊆ B` (from `A ⊂ B`) and `C≽(B) ∈ A`, it is `≽`-best in `A` too.
  have best_A_b : w.IsBestIn A ((inducedChoiceFunction ctx w hwd).choose B hB) :=
    ⟨hmem, fun x hxA => best_B.2 x (hAB.subset hxA)⟩
  -- `C≽(A)` is the `≽`-best element of `A`.
  have best_A_a : w.IsBestIn A ((inducedChoiceFunction ctx w hwd).choose A hA) :=
    (hwd A hA).exists.choose_spec
  -- `A` has a unique `≽`-best element, so the two agree: `C≽(A) = C≽(B)`.
  exact (hwd A hA).unique best_A_a best_A_b

/-!
## Condition α + small subsets ⇒ rationalizable (Lecture 3, p. 28 — § "Rationalizing")

*The first Proposition of the section.* If the domain `D` contains (at least) every
**nonempty** subset of `X` of size **at most 3**, and the choice function `C`
satisfies Condition α, then `C` is rationalizable — there is a preference relation `≽`
on `X` with `C = C≽` on all of `D`.

This is the converse direction to `inducedChoiceFunction_satisfiesConditionAlpha`
(L03-C1): there, *any* induced choice function `C≽` satisfies Condition α; here,
Condition α plus a domain rich enough to see all singletons, pairs and triples is
*sufficient* for a choice function to be induced by some preference. The book builds
the witness `≽` by `x ≽ y :⇔ x = C({x, y})`, using the size-≤-3 problems (`{x}`,
`{x, y}`, `{x, y, z}`) to read off reflexivity, completeness and transitivity, and
then Condition α to extend the agreement `C = C≽` to every `A ∈ D` of arbitrary size.
No finiteness of `X` is needed — the constructed `≽` is already complete.

### Modeling decisions

**"`D` contains all nonempty subsets of size ≤ 3" via `Set.encard`.** The
domain-richness hypothesis is rendered
`hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain`. Size is measured by
the *extended* cardinality `Set.encard A : ℕ∞`, which is `⊤` on an infinite set — so
`A.encard ≤ 3` means exactly "`A` is finite with at most 3 elements", the faithful
reading of "size at most 3". This imposes **no** finiteness on the grand set `X` (an
infinite `X` is allowed; only the small problems `A` are constrained) and **no**
`DecidableEq`/`Fintype` instance on `X` (`encard` needs none). `Set.ncard` would be
*wrong* here: it is `0` on an infinite set, so `A.ncard ≤ 3` would spuriously admit
infinite `A`.

**`A.Nonempty` is load-bearing, not incidental.** The book's family is the *nonempty*
subsets of size ≤ 3 (the resolved reading; a choice function is defined only on
nonempty problems). Without it, `A = ∅` (`encard ∅ = 0 ≤ 3`) would be forced into
`ctx.domain`, contradicting `ctx.domain_isChoiceProblem` (every member is nonempty)
and making the hypothesis unsatisfiable — a vacuous statement. With `A.Nonempty` the
family is exactly the singletons, pairs and triples the book's construction uses.

**Nothing else added.** `C` is the plain choice function of L03-D2; Condition α is the
property L03-D5, reused as the hypothesis `hα`. No finiteness of `X`, no
ordering/antisymmetry, no closure on `D` beyond the stated size-≤-3 richness, no
typeclass on `X`. The conclusion is `C.IsRationalizable` (L03-D4): the witness
preference `≽`, its well-definedness on `D`, and the completeness/transitivity it
carries are all produced *inside* the existential, never assumed — so nothing is
laundered into a premise.
-/

-- Internal helpers for `rationalizable_of_conditionAlpha_of_small_subsets` (below).
-- These are auxiliary lemmas of the Proposition's proof — not book items — so they
-- are not registered in the ledger (CLAUDE.md §2.8). They build the revealed-preference
-- relation `x ≽ y :⇔ x = C({x,y})` and its order properties from Condition α and the
-- size-≤-3 domain richness.

-- `{x, y}` is an admissible problem: nonempty of size ≤ 2 ≤ 3, hence in `D` by `hdom`.
lemma pair_mem_domain {X : Type*} {ctx : Context X}
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain) (x y : X) :
    ({x, y} : Set X) ∈ ctx.domain := by
  refine hdom ({x, y} : Set X) (Set.insert_nonempty x {y}) ?_
  calc ({x, y} : Set X).encard ≤ ({y} : Set X).encard + 1 := Set.encard_insert_le ({y} : Set X) x
    _ = 1 + 1 := by rw [Set.encard_singleton]
    _ ≤ 3 := by decide

-- `{x, y, z}` is an admissible problem: nonempty of size ≤ 3, hence in `D` by `hdom`.
lemma triple_mem_domain {X : Type*} {ctx : Context X}
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain) (x y z : X) :
    ({x, y, z} : Set X) ∈ ctx.domain := by
  refine hdom ({x, y, z} : Set X) (Set.insert_nonempty x {y, z}) ?_
  calc ({x, y, z} : Set X).encard ≤ ({y, z} : Set X).encard + 1 :=
        Set.encard_insert_le ({y, z} : Set X) x
    _ ≤ (({z} : Set X).encard + 1) + 1 := by gcongr; exact Set.encard_insert_le ({z} : Set X) y
    _ = (1 + 1) + 1 := by rw [Set.encard_singleton]
    _ ≤ 3 := by decide

-- The chosen element depends only on the *set*, not on its membership witness
-- (proof irrelevance on `hA : A ∈ ctx.domain`); so equal sets have equal choices.
lemma choose_congr {X : Type*} {ctx : Context X} (C : ChoiceFunction ctx)
    {A A' : Set X} (h : A = A') (hA : A ∈ ctx.domain) (hA' : A' ∈ ctx.domain) :
    C.choose A hA = C.choose A' hA' := by
  subst h; rfl

-- The core Condition-α consequence: if `A ⊆ B`, both admissible, and the choice from
-- `B` survives into `A`, then `A` makes the same choice. (`A = B` case: proof
-- irrelevance; `A ⊂ B` case: Condition α directly.) Everything downstream uses this.
lemma choose_eq_of_subset {X : Type*} {ctx : Context X} (C : ChoiceFunction ctx)
    (hα : C.SatisfiesConditionAlpha) {A B : Set X} (hA : A ∈ ctx.domain)
    (hB : B ∈ ctx.domain) (hsub : A ⊆ B) (hmem : C.choose B hB ∈ A) :
    C.choose A hA = C.choose B hB := by
  rcases Set.eq_or_ssubset_of_subset hsub with heq | hss
  · exact choose_congr C heq hA hB
  · exact hα A B hA hB hss hmem

-- The revealed-preference relation `x ≽ y :⇔ x = C({x, y})` (the book's construction).
def revealedRel {X : Type*} {ctx : Context X} (C : ChoiceFunction ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain) (x y : X) : Prop :=
  x = C.choose ({x, y} : Set X) (pair_mem_domain hdom x y)

-- Reflexivity of `≽`: `C({x, x}) = C({x}) = x`.
lemma revealedRel_refl {X : Type*} {ctx : Context X} (C : ChoiceFunction ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain) (x : X) :
    revealedRel C hdom x x := by
  unfold revealedRel
  have hmem := C.choose_mem ({x, x} : Set X) (pair_mem_domain hdom x x)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hmem
  exact hmem.symm

-- Completeness of `≽` (in fact for all pairs): `C({x, y})` is either `x` or `y`.
lemma revealedRel_complete {X : Type*} {ctx : Context X} (C : ChoiceFunction ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain) (x y : X)
    (_h : x ≠ y) : revealedRel C hdom x y ∨ revealedRel C hdom y x := by
  have hmem := C.choose_mem ({x, y} : Set X) (pair_mem_domain hdom x y)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hx | hy
  · exact Or.inl hx.symm
  · refine Or.inr ?_
    unfold revealedRel
    rw [choose_congr C (Set.pair_comm y x) (pair_mem_domain hdom y x) (pair_mem_domain hdom x y)]
    exact hy.symm

-- `C(A)` is `≽`-above every element of `A` (uses Condition α via `choose_eq_of_subset`;
-- needs only the pair `{C(A), x}` in `D`, so holds for every `A ∈ D` of any size).
lemma revealedRel_choose_of_mem {X : Type*} {ctx : Context X} (C : ChoiceFunction ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain)
    (hα : C.SatisfiesConditionAlpha) {A : Set X} (hA : A ∈ ctx.domain)
    {x : X} (hx : x ∈ A) : revealedRel C hdom (C.choose A hA) x := by
  have hsub : ({C.choose A hA, x} : Set X) ⊆ A := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact C.choose_mem A hA
    · exact hx
  have hcmem : C.choose A hA ∈ ({C.choose A hA, x} : Set X) := Set.mem_insert _ _
  have key := choose_eq_of_subset C hα (pair_mem_domain hdom (C.choose A hA) x) hA hsub hcmem
  unfold revealedRel
  exact key.symm

-- Antisymmetry of `≽`: `x ≽ y` and `y ≽ x` force `x = y` (via `{x, y} = {y, x}`).
lemma revealedRel_antisymm {X : Type*} {ctx : Context X} (C : ChoiceFunction ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain) {a b : X}
    (hab : revealedRel C hdom a b) (hba : revealedRel C hdom b a) : a = b := by
  unfold revealedRel at hab hba
  rw [choose_congr C (Set.pair_comm b a) (pair_mem_domain hdom b a) (pair_mem_domain hdom a b)]
    at hba
  exact hab.trans hba.symm

-- Transitivity of `≽`. Degenerate cases (some two of `x, y, z` equal) are book-silent
-- but must be supplied; the distinct case uses the triple `{x, y, z}` and Condition α:
-- `C({x,y,z})` cannot be `y` or `z` (else `x ≽ y` or `y ≽ z` collapses), so it is `x`,
-- whence `C({x, z}) = x`, i.e. `x ≽ z`.
lemma revealedRel_trans {X : Type*} {ctx : Context X} (C : ChoiceFunction ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain)
    (hα : C.SatisfiesConditionAlpha) (x y z : X)
    (hxy : revealedRel C hdom x y) (hyz : revealedRel C hdom y z) :
    revealedRel C hdom x z := by
  by_cases hxyeq : x = y
  · rwa [hxyeq]
  by_cases hyzeq : y = z
  · rwa [← hyzeq]
  by_cases hxzeq : x = z
  · rw [← hxzeq]; exact revealedRel_refl C hdom x
  -- `x, y, z` pairwise distinct.
  unfold revealedRel at hxy hyz ⊢
  have hT : ({x, y, z} : Set X) ∈ ctx.domain := triple_mem_domain hdom x y z
  have hsub_xy : ({x, y} : Set X) ⊆ {x, y, z} := by
    intro a ha; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢; tauto
  have hsub_yz : ({y, z} : Set X) ⊆ {x, y, z} := by
    intro a ha; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢; tauto
  have hsub_xz : ({x, z} : Set X) ⊆ {x, y, z} := by
    intro a ha; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢; tauto
  -- `C({x,y,z}) ≠ y`, else `x ≽ y` would give `x = y`.
  have hne_y : C.choose ({x, y, z} : Set X) hT ≠ y := by
    intro hcy
    have hmem : C.choose ({x, y, z} : Set X) hT ∈ ({x, y} : Set X) := by rw [hcy]; simp
    have key := choose_eq_of_subset C hα (pair_mem_domain hdom x y) hT hsub_xy hmem
    rw [key, hcy] at hxy
    exact hxyeq hxy
  -- `C({x,y,z}) ≠ z`, else `y ≽ z` would give `y = z`.
  have hne_z : C.choose ({x, y, z} : Set X) hT ≠ z := by
    intro hcz
    have hmem : C.choose ({x, y, z} : Set X) hT ∈ ({y, z} : Set X) := by rw [hcz]; simp
    have key := choose_eq_of_subset C hα (pair_mem_domain hdom y z) hT hsub_yz hmem
    rw [key, hcz] at hyz
    exact hyzeq hyz
  -- Hence `C({x,y,z}) = x`.
  have htmem := C.choose_mem ({x, y, z} : Set X) hT
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htmem
  have hcx : C.choose ({x, y, z} : Set X) hT = x := by
    rcases htmem with h | h | h
    · exact h
    · exact absurd h hne_y
    · exact absurd h hne_z
  -- So `C({x, z}) = x`, i.e. `x ≽ z`.
  have hmem_xz : C.choose ({x, y, z} : Set X) hT ∈ ({x, z} : Set X) := by rw [hcx]; simp
  have key := choose_eq_of_subset C hα (pair_mem_domain hdom x z) hT hsub_xz hmem_xz
  rw [key, hcx]

/-- **Condition α with a rich enough domain implies rationalizability** (Lecture 3,
p. 28, § "Rationalizing"; the first Proposition of the section). If the domain `D` of
the context `(X, D)` contains every **nonempty** subset of `X` of size **at most 3**
(`hdom`), and the choice function `C` satisfies Condition α (`hα`), then `C` is
rationalizable (L03-D4): some preference relation `≽` on `X` has `C = C≽` on all of `D`.

The size-≤-3 richness is measured by the extended cardinality `Set.encard` (`⊤` on an
infinite set), so it imposes **no** finiteness on `X` and no typeclass on the carrier;
`A.Nonempty` restricts the family to the singletons/pairs/triples the book's
construction (`x ≽ y :⇔ x = C({x, y})`) uses, and keeps the hypothesis satisfiable.
`C` is the plain choice function of L03-D2 and `hα` reuses Condition α (L03-D5); the
witness `≽` and its well-definedness are produced inside the conclusion's existential,
not assumed. See the section docstring above for the full modeling rationale. -/
theorem rationalizable_of_conditionAlpha_of_small_subsets {X : Type*} {ctx : Context X}
    (C : ChoiceFunction ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain)
    (hα : C.SatisfiesConditionAlpha) :
    C.IsRationalizable := by
  -- Build the revealed-preference weak order `≽` (`x ≽ y :⇔ x = C({x, y})`).
  let w : WeakPreference X :=
    ⟨revealedRel C hdom, revealedRel_refl C hdom, revealedRel_complete C hdom,
      revealedRel_trans C hdom hα⟩
  -- `C(A)` is a `≽`-best element of every `A ∈ D`.
  have hbest : ∀ (A : Set X) (hA : A ∈ ctx.domain), w.IsBestIn A (C.choose A hA) :=
    fun A hA => ⟨C.choose_mem A hA, fun x hx => revealedRel_choose_of_mem C hdom hα hA hx⟩
  -- `≽`-best elements are unique (antisymmetry).
  have huniq : ∀ (A : Set X) (a b : X), w.IsBestIn A a → w.IsBestIn A b → a = b := by
    intro A a b ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    exact revealedRel_antisymm C hdom (ha2 b hb1) (hb2 a ha1)
  -- Well-definedness of `C≽` on `D`: a unique `≽`-best element for every `A ∈ D`.
  have hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a := by
    intro A hA
    exact ⟨C.choose A hA, hbest A hA, fun b hb => huniq A b (C.choose A hA) hb (hbest A hA)⟩
  -- `C = C≽` on `D`: both are the unique `≽`-best element of each problem.
  refine ⟨w, hwd, ?_⟩
  intro A hA
  have h2 : w.IsBestIn A ((inducedChoiceFunction ctx w hwd).choose A hA) :=
    (hwd A hA).exists.choose_spec
  exact (hwd A hA).unique (hbest A hA) h2

/-!
## Condition α + union-closed domain ⇒ rationalizable (Lecture 3, pp. 28–29 — § "Rationalizing")

*The second Proposition of the section — the book's "different version of the above
proposition".* If the domain `D` is closed under binary union — `A, B ∈ D ⇒ A ∪ B ∈ D` —
and the choice function `C` satisfies Condition α, then `C` is rationalizable: there is a
preference relation `≽` on `X` with `C = C≽` on all of `D`.

This is the union-closure counterpart of `rationalizable_of_conditionAlpha_of_small_subsets`
(L03-P1). L03-P1 obtains sufficiency from a **richness** condition (`D` contains every
nonempty subset of size ≤ 3); here the *same* conclusion follows instead from a **closure**
condition (`D` is closed under binary union). Neither adds finiteness of `X`.

### The book's argument (context; not prescriptive)

The book defines a strict relation `R` by `x R y :⇔ x ≠ y ∧ ∃ A ∈ D (y ∈ A ∧ C(A) = x)`,
shows — using union-closure and Condition α (via `C(A ∪ B) = x`) — that `R` is acyclic and
asymmetric, then invokes *"a well-known proposition in Set Theory (which you proved for finite
sets in Problem 4 of Problem Set 1)"* — the **general (arbitrary-set) order-extension theorem**
— to extend `R` to a preference relation `≽`, whence `C(A) ≽ x` for all `x ∈ A` and so
`C(A) = C≽(A)`. The book is explicit that Problem 4 (PS1-P4) covered only the *finite* case and
that here the extension is used in its **general** form.

### Modeling decisions

**No finiteness of `X`.** The Proposition assumes nothing about the size of `X`, and the book's
own proof relies on the *general* order-extension theorem — not the finite Problem-4 version.
Adding `[Finite X]` / `[Fintype X]` would be a silent strengthening the book does not license
(CLAUDE.md §2.5, §7 red line 6), so **none is imposed**: `X : Type*` carries no typeclass. (That
the repo's current order-extension lemma is finite-only is a *proof-stage* dependency for the
scout/prover to confront, never a reason to weaken this statement.)

**Union-closure stated for two members, matching the book.** The hypothesis is the binary
`∀ A B ∈ D, A ∪ B ∈ D` (`hunion`), exactly as the book writes it. Closure under arbitrary
finite nonempty unions follows by induction but is **not** assumed as a stronger premise.
Union-closure is consistent with the standing nonemptiness of each `A ∈ D` (a union of
nonempty sets is nonempty), so it imposes no hidden condition on the carrier.

**Nothing else added.** `C` is the plain choice function of L03-D2; Condition α is reused as
`hα` (L03-D5); the conclusion is `C.IsRationalizable` (L03-D4), whose witness `≽`, its
well-definedness on `D`, and its order properties are all produced inside the existential,
never assumed — so nothing is laundered into a premise.
-/

-- Internal helpers for `rationalizable_of_conditionAlpha_of_union_closed` (below).
-- These are auxiliary lemmas of the Proposition's proof — not book items — so they are
-- not registered in the ledger (CLAUDE.md §2.8). They build the book's strict
-- revealed-preference relation `x R y :⇔ x ≠ y ∧ (some admissible problem containing y
-- chooses x)` and establish its transitivity (the crux), using union-closure of `D`
-- together with Condition α.

-- The book's strict revealed-preference relation `R` (Lecture 3, p. 28): `x R y` holds
-- when `x ≠ y` and there is an admissible problem `A ∈ D` with `y ∈ A` and `C(A) = x`.
def strictRevealedRel {X : Type*} {ctx : Context X} (C : ChoiceFunction ctx)
    (x y : X) : Prop :=
  x ≠ y ∧ ∃ (A : Set X) (hA : A ∈ ctx.domain), y ∈ A ∧ C.choose A hA = x

-- Transitivity of `R` (the crux of the Proposition). Given `x R y` (via `A ∈ D`) and
-- `y R z` (via `B ∈ D`): `A ∪ B ∈ D` by union-closure; `C(A ∪ B)` lies in `A ∪ B`, so
-- by Condition α (`choose_eq_of_subset`) it equals `x` (via `A`) or `y` (via `B`). It is
-- not `y` (else `y ∈ A` would force `C(A) = y ≠ x`), so `C(A ∪ B) = x`; and `x ∉ B`
-- (else `C(B) = x ≠ y`), so `x ≠ z` (as `z ∈ B`). Then `A ∪ B` witnesses `x R z`.
lemma strictRevealedRel_trans {X : Type*} {ctx : Context X} (C : ChoiceFunction ctx)
    (hunion : ∀ A B : Set X, A ∈ ctx.domain → B ∈ ctx.domain → A ∪ B ∈ ctx.domain)
    (hα : C.SatisfiesConditionAlpha) {x y z : X}
    (hxy : strictRevealedRel C x y) (hyz : strictRevealedRel C y z) :
    strictRevealedRel C x z := by
  obtain ⟨hxy_ne, A, hA, hyA, hCA⟩ := hxy
  obtain ⟨hyz_ne, B, hB, hzB, hCB⟩ := hyz
  have hAB : (A ∪ B) ∈ ctx.domain := hunion A B hA hB
  have hc_mem : C.choose (A ∪ B) hAB ∈ A ∪ B := C.choose_mem (A ∪ B) hAB
  have hsubA : A ⊆ A ∪ B := Set.subset_union_left
  have hsubB : B ⊆ A ∪ B := Set.subset_union_right
  -- `C(A ∪ B) ≠ y`: else `C(A ∪ B) = y ∈ A`, so `C(A) = C(A ∪ B) = y`, but `C(A) = x ≠ y`.
  have hne_cy : C.choose (A ∪ B) hAB ≠ y := by
    intro hcy
    have hcA : C.choose (A ∪ B) hAB ∈ A := by rw [hcy]; exact hyA
    have key := choose_eq_of_subset C hα hA hAB hsubA hcA
    rw [hCA, hcy] at key
    exact hxy_ne key
  -- Hence `C(A ∪ B) = x` (it lies in `A ∪ B`; the `∈ B ⇒ = y` branch is excluded).
  have hcx : C.choose (A ∪ B) hAB = x := by
    rcases hc_mem with hcA | hcB
    · have key := choose_eq_of_subset C hα hA hAB hsubA hcA
      rw [hCA] at key
      exact key.symm
    · have key := choose_eq_of_subset C hα hB hAB hsubB hcB
      rw [hCB] at key
      exact absurd key.symm hne_cy
  -- `x ∉ B`: else `x = C(A ∪ B) ∈ B`, so `C(B) = C(A ∪ B) = x`, but `C(B) = y ≠ x`.
  have hxB : x ∉ B := by
    intro hxmem
    have hcB : C.choose (A ∪ B) hAB ∈ B := by rw [hcx]; exact hxmem
    have key := choose_eq_of_subset C hα hB hAB hsubB hcB
    rw [hCB, hcx] at key
    exact hxy_ne key.symm
  -- Witness `x R z` by `A ∪ B` (`z ∈ A ∪ B`, `C(A ∪ B) = x`, and `x ≠ z`).
  refine ⟨?_, A ∪ B, hAB, hsubB hzB, hcx⟩
  rintro rfl
  exact hxB hzB

/-- **Condition α with a union-closed domain implies rationalizability** (Lecture 3,
pp. 28–29, § "Rationalizing"; the second Proposition of the section — the "different version"
of the first). If the domain `D` of the context `(X, D)` is closed under binary union —
`A, B ∈ D ⇒ A ∪ B ∈ D` (`hunion`) — and the choice function `C` satisfies Condition α
(`hα`), then `C` is rationalizable (L03-D4): some preference relation `≽` on `X` has
`C = C≽` on all of `D`.

The union-closure hypothesis is the **binary** form the book states (`hunion`), not
strengthened to arbitrary finite unions. **No finiteness or typeclass is imposed on `X`**: the
book's argument uses the *general* (arbitrary-set) order-extension theorem — it notes Problem 4
(PS1-P4) proved only the finite case — so `[Finite X]`/`[Fintype X]` would be an unfaithful
strengthening (CLAUDE.md §7 red line 6). `C` is the plain choice function of L03-D2, `hα` reuses
Condition α (L03-D5); the witness `≽` and its well-definedness are produced inside the
conclusion's existential, not assumed. See the section docstring above for the full modeling
rationale. -/
theorem rationalizable_of_conditionAlpha_of_union_closed {X : Type*} {ctx : Context X}
    (C : ChoiceFunction ctx)
    (hunion : ∀ A B : Set X, A ∈ ctx.domain → B ∈ ctx.domain → A ∪ B ∈ ctx.domain)
    (hα : C.SatisfiesConditionAlpha) :
    C.IsRationalizable := by
  -- The book's strict revealed relation `R` (`strictRevealedRel C`) is irreflexive
  -- (built-in `x ≠ y`) and transitive (`strictRevealedRel_trans`), hence asymmetric and
  -- acyclic; extend it to a strict complete ordering `r'` and take `≽` = reflexive closure.
  have hRtrans : ∀ x y z : X, strictRevealedRel C x y → strictRevealedRel C y z →
      strictRevealedRel C x z :=
    fun x y z hxy hyz => strictRevealedRel_trans C hunion hα hxy hyz
  -- Asymmetry: `R x y ∧ R y x ⇒ R x x` by transitivity, but `R x x` demands `x ≠ x`.
  have hRasymm : ∀ x y : X, strictRevealedRel C x y → ¬ strictRevealedRel C y x := by
    intro x y hxy hyx
    obtain ⟨hne, _⟩ := hRtrans x y x hxy hyx
    exact hne rfl
  have hRacyc : IsAcyclic (strictRevealedRel C) := isAcyclic_of_asymm_trans hRasymm hRtrans
  -- Extend `R` to a strict complete ordering `r'` (general order-extension theorem).
  obtain ⟨r', hext, hco⟩ :=
    exists_completeOrdering_extension_general (strictRevealedRel C) hRasymm hRacyc
  -- Build the weak preference `≽` as the reflexive closure of `r'`: `a ≽ b :⇔ a = b ∨ r' a b`.
  let w : WeakPreference X :=
    { rel := fun a b => a = b ∨ r' a b
      refl := fun a => Or.inl rfl
      complete := by
        intro a b hab
        rcases hco.complete a b hab with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      trans := by
        intro a b c hab hbc
        rcases hab with rfl | hab
        · exact hbc
        rcases hbc with rfl | hbc
        · exact Or.inr hab
        · exact Or.inr (hco.trans a b c hab hbc) }
  -- `≽`-antisymmetry (from asymmetry of `r'`): rules out `r' a b ∧ r' b a`.
  have hwanti : ∀ a b : X, w.rel a b → w.rel b a → a = b := by
    intro a b hab hba
    rcases hab with rfl | hab
    · rfl
    rcases hba with rfl | hba
    · rfl
    · exact absurd hba (hco.asymm a b hab)
  -- `C(A)` is a `≽`-best element of every `A ∈ D`: for `x ∈ A`, either `x = C(A)`
  -- (`≽`-reflexivity) or `C(A) R x` (witnessed by `A`), so `r' (C(A)) x`, so `C(A) ≽ x`.
  have hbest : ∀ (A : Set X) (hA : A ∈ ctx.domain), w.IsBestIn A (C.choose A hA) := by
    intro A hA
    refine ⟨C.choose_mem A hA, ?_⟩
    intro x hx
    by_cases hxeq : C.choose A hA = x
    · exact Or.inl hxeq
    · have hR : strictRevealedRel C (C.choose A hA) x := ⟨hxeq, A, hA, hx, rfl⟩
      exact Or.inr (hext _ _ hR)
  -- `≽`-best elements are unique (antisymmetry).
  have huniq : ∀ (A : Set X) (a b : X), w.IsBestIn A a → w.IsBestIn A b → a = b := by
    intro A a b ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    exact hwanti a b (ha2 b hb1) (hb2 a ha1)
  -- Well-definedness of `C≽` on `D`: a unique `≽`-best element for every `A ∈ D`.
  have hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a := by
    intro A hA
    exact ⟨C.choose A hA, hbest A hA, fun b hb => huniq A b (C.choose A hA) hb (hbest A hA)⟩
  -- `C = C≽` on `D`: both are the unique `≽`-best element of each problem.
  refine ⟨w, hwd, ?_⟩
  intro A hA
  have h2 : w.IsBestIn A ((inducedChoiceFunction ctx w hwd).choose A hA) :=
    (hwd A hA).exists.choose_spec
  exact (hwd A hA).unique (hbest A hA) h2

end Rubinstein.Lecture03

namespace Rubinstein.Lecture03

open Rubinstein.Lecture01

variable {X : Type*}

/-- **The book's domain "all non-empty subsets of `X`"** (Problem Set 3, Problem 3,
printed p. 44). The `Context` (L03-D1) whose admissible domain is **every** nonempty
subset of `X` — the setting over which the problem's three correspondences are defined.
Each admissible problem is a choice problem (nonempty) by definition, so
`domain_isChoiceProblem` holds on the nose. -/
def fullContext (X : Type*) : Context X where
  domain := {A | A.Nonempty}
  domain_isChoiceProblem := fun _ hA => hA

end Rubinstein.Lecture03

namespace Rubinstein.Lecture03

open Rubinstein.Lecture01

/-- **Path independence for choice functions** (Problem Set 3, Problem 2; printed p. 44;
the book's "The definition applies also to choice functions."). The choice function `C`
for a context `(X, D)` *satisfies path independence* when, for every admissible problem
`A ∈ D` and every partition of `A` into two admissible pieces `A₁, A₂ ∈ D` — nonempty,
`A = A₁ ∪ A₂`, `A₁ ∩ A₂ = ∅` — whose pooled choice `{C(A₁), C(A₂)}` is itself admissible
(`hU`), we have `C(A) = C({C(A₁), C(A₂)})`.

Everything else parallels the correspondence version
(`ChoiceCorrespondence.SatisfiesPathIndependence`): membership witnesses as
well-definedness guards imposing no domain closure, the book's partition clauses
verbatim (the redundant nonemptiness kept for fidelity). `C` is the plain choice function
of L03-D2; no preference relation and no typeclass on `X`. See the file docstring of
`book/lean/Rubinstein/Lecture03/Problems/PathIndependence.lean` for the full modeling rationale.

**Election** (disclosed here and in the equation row of ledger `PS3-P2`'s *Definition*
table, whose *Book* cell transcribes the printed extension to choice functions): the page
prints no formula for a choice function, and the pooled choice `C(A₁) ∪ C(A₂)` of the two
chosen elements is rendered as the two-element set `{C(A₁), C(A₂)}`.

READING: UNELECTED — printed p. 44 prints path independence with no domain for it; every
reading within the bound of the `PANEL RULING` of 2026-10-18 on `PS3-P2` J1
(`ledger/panel-rulings.md`) is registered, one for each value of `PathIndependenceReading`
(ledger `PS3-P2-readings`); the guarded reading (ledger `PS3-P2`) and the asserted reading
(ledger `PS3-P2-closed`) are each registered as their own target; none is elected. -/
def ChoiceFunction.SatisfiesPathIndependence {X : Type*} {ctx : Context X}
    (C : ChoiceFunction ctx) : Prop :=
  ∀ (A A₁ A₂ : Set X) (hA : A ∈ ctx.domain) (hA₁ : A₁ ∈ ctx.domain)
    (hA₂ : A₂ ∈ ctx.domain)
    (hU : ({C.choose A₁ hA₁, C.choose A₂ hA₂} : Set X) ∈ ctx.domain),
    A₁.Nonempty → A₂.Nonempty → A = A₁ ∪ A₂ → A₁ ∩ A₂ = ∅ →
      C.choose A hA = C.choose ({C.choose A₁ hA₁, C.choose A₂ hA₂} : Set X) hU

end Rubinstein.Lecture03
