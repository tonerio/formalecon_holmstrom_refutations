/-
Lecture 3 — Choice: the Satisficing Procedure.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the **satisficing procedure** of Lecture 3 (Herbert Simon's
"satisficing"), printed pp. 29–30 (PDF pp. 39–40), § "The Satisficing Procedure":
the choice function `C_{v,v*,O}` built from a valuation `v`, a threshold `v*`, and an
ordering `O`.

It continues the "choice" topic begun in `book/lean/Rubinstein/Lecture03/Choice.lean` (the
context `(X, D)`, the choice function `C`, the rational choice function `C≽`,
rationalizability and Condition α), split into its own file because the satisficing
construction is a distinct sub-concept (CLAUDE.md §2.3 / §3.1) and `Choice.lean` is
already large. It reuses that file's `Context` / `ChoiceFunction`, and Lecture 1's
"ordering" notion `IsCompleteOrdering` (`book/lean/Rubinstein/Lecture01/OrderExtension.lean`: a
complete-on-distinct-pairs, asymmetric, transitive relation — exactly the book's
"ordering (i.e., a complete, asymmetric and transitive binary relation)").

The book proves two results about this object — that it satisfies Condition α, and
that it is rationalizable — which are *separate* formalization targets, not part of
this definition.

Import narrowly (CLAUDE.md §3.4): add the specific `Mathlib.*` modules each item
needs — never a bare `import Mathlib`. A later lecture importing earlier ones (Choice,
OrderExtension) is an allowed one-way edge (CLAUDE.md §3.3).
-/

import Rubinstein.Lecture03.Choice
import Rubinstein.Lecture01.OrderExtension
import Mathlib.Data.Real.Basic

namespace Rubinstein.Lecture03

open Rubinstein.Lecture01

variable {X : Type*}

/-!
## First and last element under an ordering (Lecture 3, p. 29 — § "The Satisficing Procedure")

The satisficing procedure arranges a set `A` "in a list `L(A, O)` according to the
ordering `O`" and reads off its **first** or **last** element. For a strict ordering
`O` (`IsCompleteOrdering`: complete on distinct pairs, asymmetric, transitive) these
are the two extremes of `O` on the set:

* the **first** (top) element — `a ∈ S` with `O a x` for every other `x ∈ S`
  (`a` is `O`-above all of `S`);
* the **last** (bottom) element — `a ∈ S` with `O x a` for every other `x ∈ S`
  (`a` is `O`-below all of `S`).

### Direction convention (extractor flag [C])

The book does not fix whether "first" is the `O`-maximal or `O`-minimal end; the two
are mirror images and the choice changes no mathematics. We fix **"first" = the
`O`-greatest element, "last" = the `O`-least**, consistent with the rationalization
paragraph (p. 30), where the satisficers are placed "on top, ordered according to `O`"
and maximizing yields "the first element (according to `O`)".

### Why native predicates, not Mathlib `IsGreatest` / `Maximal`

`O` is a bare relation `X → X → Prop`, not an `LE` / `Preorder` on `X`. Mathlib's
`IsGreatest` / `IsLeast` / `Maximal` / `Minimal` all need an order typeclass on the
carrier; using them would force an `LE X` instance derived from `O` — a carrier
instance the book does not supply (a silent hypothesis, CLAUDE.md §2.5). So these are
native predicates over the bare `O`, imposing no typeclass on `X`. The `x ≠ a` guard
is required because an ordering `O` is irreflexive (asymmetric), so `O a a` is false.

Because `O` is complete / asymmetric / transitive, the first and last element of a set
are **unique when they exist** (asymmetry rules out two distinct extremes); existence
is the genuine content — see `IsSatisficingChoice` and the well-definedness note on
`satisficingChoiceFunction`.
-/

/-- `a` is the **first (top) element of `S` under the ordering `O`** (Lecture 3,
p. 29): `a ∈ S`, and `a` is `O`-above every other element of `S` — `O a x` for all
`x ∈ S` with `x ≠ a`. (The `x ≠ a` guard is needed because an ordering `O` is
irreflexive.) See the section docstring for the direction convention and why this is
a native predicate over the bare relation `O`. -/
def IsFirstUnder (O : X → X → Prop) (S : Set X) (a : X) : Prop :=
  a ∈ S ∧ ∀ x ∈ S, x ≠ a → O a x

/-- `a` is the **last (bottom) element of `S` under the ordering `O`** (Lecture 3,
p. 29): `a ∈ S`, and `a` is `O`-below every other element of `S` — `O x a` for all
`x ∈ S` with `x ≠ a`. See the section docstring for the direction convention. -/
def IsLastUnder (O : X → X → Prop) (S : Set X) (a : X) : Prop :=
  a ∈ S ∧ ∀ x ∈ S, x ≠ a → O x a

/-!
## The satisficing set and the satisficing choice (Lecture 3, p. 29)

Call `x` **satisfactory** when `v x ≥ v*`. The **satisficing set of `A`** is
`S(A) = {x ∈ A | v x ≥ v*}` — the satisfactory elements available in `A`
(`satisficingSet`; the book's `{x | v(x) ≥ v*}` intersected with `A`). The book's rule
then reads:

* if `A` has a satisfactory element (`S(A) ≠ ∅`), choose the **first** satisfactory
  element — the `O`-first element of `S(A)`;
* if `A` has none (`S(A) = ∅`), choose the **last** element of `A` — the `O`-last
  element of `A`.

`IsSatisficingChoice O v v* A a` is exactly this two-case rule: `a` is *the* element
the procedure selects from `A`.
-/

/-- The **satisficing set of `A`**: the satisfactory elements available in `A`,
`S(A) = {x ∈ A | v x ≥ v*}` (Lecture 3, p. 29 — the book's `{x | v(x) ≥ v*}`
intersected with `A`). "Satisfactory" means the valuation `v` is at least the
threshold `vStar` (`vStar ≤ v x`, the book's `v(x) ≥ v*`). -/
def satisficingSet (v : X → ℝ) (vStar : ℝ) (A : Set X) : Set X :=
  {x | x ∈ A ∧ vStar ≤ v x}

/-- **The satisficing choice from `A`** (Lecture 3, p. 29): `a` is the element the
satisficing procedure selects from `A` under valuation `v`, threshold `vStar`, and
ordering `O`. The book's two cases:

* `S(A) ≠ ∅` — some element of `A` is satisfactory — and `a` is the `O`-**first**
  satisfactory element (`IsFirstUnder O (satisficingSet v vStar A) a`); or
* `S(A) = ∅` — no element of `A` is satisfactory — and `a` is the `O`-**last**
  element of `A` (`IsLastUnder O A a`).

The two cases are complementary (`S(A)` is either nonempty or empty), so `a` is
determined; under an ordering `O` it is moreover unique (see the well-definedness note
on `satisficingChoiceFunction`). -/
def IsSatisficingChoice (O : X → X → Prop) (v : X → ℝ) (vStar : ℝ)
    (A : Set X) (a : X) : Prop :=
  ((satisficingSet v vStar A).Nonempty ∧ IsFirstUnder O (satisficingSet v vStar A) a)
  ∨ (satisficingSet v vStar A = ∅ ∧ IsLastUnder O A a)

/-- (Internal helper, not a book item.) The satisficing choice from `A` lies in `A`:
in the first case it is a satisfactory element of `A`, in the second the `O`-last
element of `A`. Used to discharge the `choose_mem` field of `satisficingChoiceFunction`. -/
lemma mem_of_isSatisficingChoice {O : X → X → Prop} {v : X → ℝ} {vStar : ℝ}
    {A : Set X} {a : X} (h : IsSatisficingChoice O v vStar A a) : a ∈ A := by
  rcases h with ⟨_, hfirst⟩ | ⟨_, hlast⟩
  · exact hfirst.1.1
  · exact hlast.1

-- (Internal helper, not a book item.) Monotonicity of the satisficing set: enlarging
-- the menu can only add satisfactory elements. Uses no property of `O`.
lemma satisficingSet_mono {v : X → ℝ} {vStar : ℝ} {A B : Set X} (h : A ⊆ B) :
    satisficingSet v vStar A ⊆ satisficingSet v vStar B := by
  intro x hx
  exact ⟨h hx.1, hx.2⟩

-- (Internal helper, not a book item.) The p. 29 restriction argument: if `a` is the
-- satisficing choice from `B` and `a ∈ A ⊆ B`, then `a` is also the satisficing choice
-- from `A`. This is the mathematical crux of Condition α for the satisficing scheme.
-- Uses no property of `O` (only `satisficingSet_mono` and set-emptiness bookkeeping).
lemma isSatisficingChoice_of_subset {O : X → X → Prop} {v : X → ℝ} {vStar : ℝ}
    {A B : Set X} {a : X} (hAB : A ⊆ B) (hmem : a ∈ A)
    (h : IsSatisficingChoice O v vStar B a) : IsSatisficingChoice O v vStar A a := by
  rcases h with ⟨_, hfirst⟩ | ⟨hSB_empty, hlast⟩
  · -- `a` satisfices in `B`: it is the `O`-first satisfactory element, and stays so in `A`.
    have haS : a ∈ satisficingSet v vStar A := ⟨hmem, hfirst.1.2⟩
    exact Or.inl ⟨⟨a, haS⟩, haS,
      fun x hxS hne => hfirst.2 x (satisficingSet_mono hAB hxS) hne⟩
  · -- Nothing in `B` satisfices, so nothing in `A ⊆ B` does; `a` is `O`-last of `B`,
    -- hence of `A`.
    exact Or.inr ⟨Set.subset_eq_empty (satisficingSet_mono hAB) hSB_empty, hmem,
      fun x hxA hne => hlast.2 x (hAB hxA) hne⟩

/-!
## The satisficing choice function `C_{v,v*,O}` (Lecture 3, pp. 29–30 — § "The Satisficing Proc.")

*"Let `v : X → ℝ` be a valuation of the elements in `X`, and let `v* ∈ ℝ` be a
threshold of satisfaction. Let `O` be an ordering of the alternatives in `X`. Given a
set `A`, the decision maker arranges the elements of this set in a list `L(A, O)`
according to the ordering `O`. He then chooses the first element in `L(A, O)` that has
a `v`-value at least as large as `v*`. If there is no such element in `A`, the decision
maker chooses the last element in `L(A, O)`."*

Given a context `(X, D)` and the data `(v, v*, O)` — with `O` an ordering — the
satisficing procedure determines a `ChoiceFunction` (L03-D2): to each `A ∈ D` it
assigns the satisficing choice `IsSatisficingChoice O v v* A ·`.

### Modeling decisions

**`O` is an ordering (extractor flag [A]).** The book's "ordering" is *a complete,
asymmetric, transitive binary relation* (its own gloss, p. 27), i.e. a strict linear
order — **not** the weak preference `≽` (`WeakPreference`). This is Lecture 1's
`IsCompleteOrdering` (`OrderExtension.lean`), reused verbatim. `O` is carried as a bare
relation `O : X → X → Prop` together with the ordering hypothesis `IsCompleteOrdering O`,
matching the codebase's unbundled ordering vocabulary (`exists_completeOrdering_extension`).
Asymmetry is what makes the selected element single (ties would break "first / last"
uniqueness). This ordering hypothesis is part of the book's stated data ("Let `O` be an
ordering"); it is carried in the signature but not referenced in the constructor body,
which reads only the well-definedness witness `hwd` — exactly as `inducedChoiceFunction`
(L03-D3) carries `w`'s preference axioms in its type yet uses none of them in its body.

**Well-definedness without finiteness (extractor flag [B]).** "First satisfactory
element" and "last element" presuppose that `S(A)` has an `O`-first element and `A` an
`O`-last element. This holds automatically when each problem `A ∈ D` is finite (the
book's "arranges the elements in a list"), but the book states **no** finiteness
condition. Imposing `[Finite X]` or "each `A` finite" would be a silent strengthening
(CLAUDE.md §2.5, §7 red line 6). Instead the existence of the selected element is
carried as the well-definedness hypothesis `hwd` — a genuine external side condition on
`(v, v*, O, D)`, exactly the book's implicit "arranged in a list" proviso, and the same
device used for the rational choice function `C≽` (L03-D3). No finiteness, no typeclass
on `X`.

**`∃!` mirrors `inducedChoiceFunction`; uniqueness is automatic here.** `hwd` is phrased
`∀ A ∈ D, ∃! a, IsSatisficingChoice O v v* A a`, the same shape as L03-D3's
well-definedness. Its **existence** part is the genuine content ([B]). Its
**uniqueness** part demands nothing extra of the caller: given the ordering hypothesis
(so `O` is asymmetric), a set has at most one `O`-first and at most one `O`-last
element, so `∃!` is *equivalent* to `∃` here — it changes no mathematics, and makes the
selected element manifestly *the* one the book's definite article ("the first / the last
element") names.

**Direction convention (extractor flag [C]).** "First" = `O`-greatest, "last" =
`O`-least; the mirror choice changes nothing (see `IsFirstUnder` / `IsLastUnder`).

The construction reads off the (unique) satisficing element via classical choice, so it
is `noncomputable` — a proof-internal use of `Classical.choice` (recorded only in
`#print axioms`), **not** a typeclass on `X`.
-/

/-- **The satisficing choice function `C_{v,v*,O}`** (Lecture 3, pp. 29–30,
§ "The Satisficing Procedure"; Herbert Simon's *satisficing*). Given a context
`(X, D)`, a valuation `v : X → ℝ`, a threshold `v* = vStar`, and an ordering `O`
(`_hO : IsCompleteOrdering O` — complete on distinct pairs, asymmetric, transitive),
and *assuming it is well-defined* — every problem `A ∈ D` has a (unique) satisficing
choice (`hwd`) — `C_{v,v*,O}` is the `ChoiceFunction` (L03-D2) assigning to each
`A ∈ D` the satisficing choice: the `O`-first satisfactory element of `A` if one
exists, otherwise the `O`-last element of `A`.

`O` is the book's "ordering" (Lecture 1's `IsCompleteOrdering`), **not** a weak
preference. The well-definedness `hwd` is the book's implicit "arranged in a list"
proviso rendered **without** imposing finiteness on `X` or on any `A` (extractor flag
[B]); its uniqueness part is automatic from the ordering hypothesis and demands nothing
extra. The ordering hypothesis is carried in the signature (as `_hO`) as the book's
"Let `O` be an ordering" datum; the constructor body reads only the well-definedness
witness `hwd`, exactly as `inducedChoiceFunction`'s body uses none of `w`'s bundled
preference axioms. See the section docstring above for the full modeling rationale (why
`IsCompleteOrdering`; the finiteness-free well-definedness; the `∃!` and direction
conventions). -/
noncomputable def satisficingChoiceFunction
    (ctx : Context X) (v : X → ℝ) (vStar : ℝ) (O : X → X → Prop)
    (_hO : IsCompleteOrdering O)
    (hwd : ∀ A ∈ ctx.domain, ∃! a, IsSatisficingChoice O v vStar A a) :
    ChoiceFunction ctx where
  choose A hA := (hwd A hA).exists.choose
  choose_mem A hA := mem_of_isSatisficingChoice (hwd A hA).exists.choose_spec

/-!
## Satisficing choice function satisfies Condition α (Lecture 3, p. 29 — § "The Satisficing Proc.")

*"Any function which belongs to this scheme is characterize[d] by its domain, the
function `v`, the threshold `v*` and the ordering `O`. We now show that any such choice
function satisfies condition α. Assume that `a` is chosen from `B` and is also a member
of `A ⊂ B`. The list `L(A, O)` is obtained from `L(B, O)` by eliminating all elements in
`B − A`. If `v(a) ≥ v*`, then `a` is the first satisfactory element in both `L(B, O)` and
`L(A, O)`. Thus, `a` is chosen from `A`. If all elements in `B` are unsatisfactory, then
`a` must be the last element in `L(B, O)`. Since `A` is a subset of `B`, all elements in
`A` are unsatisfactory and `a` is the last element in `L(A, O)`. Thus, `a` is chosen from
`A`."*

This is the book's Claim, stated in the running text immediately after the satisficing
choice function (L03-D6): every satisficing choice function `C_{v,v*,O}` satisfies
Condition α (L03-D5). It is the "satisficing is a genuine second procedure" observation —
the satisficing scheme, though phrased without reference to a preference relation, is still
contraction-consistent (and, on p. 30, rationalizable).

### Modeling decisions

**Hypotheses = exactly `C_{v,v*,O}`'s definitional inputs.** The claim is a one-way "any
such choice function satisfies condition α". Its hypotheses are precisely the inputs that
L03-D6 (`satisficingChoiceFunction`) already requires — the context `(X, D)` (`ctx`), the
valuation `v`, the threshold `vStar`, the ordering `O` with its ordering axioms
(`hO : IsCompleteOrdering O`), and the well-definedness proviso `hwd` (every `A ∈ D` has a
unique satisficing choice). Nothing is added.

**No domain assumption (extractor flag).** The book is explicit — "any such choice
function" — and its p. 29 argument reasons directly per pair `A ⊂ B`, using no closure or
richness on `D`. So **no** domain condition is imposed here: unlike the two rationalizability
Propositions (L03-P1 size-≤-3 richness, L03-P2 union-closure), this claim needs none. No
finiteness, no ordering strengthening, no typeclass on `X`.

**`hwd` is a genuine premise, not laundering.** `C_{v,v*,O} = satisficingChoiceFunction ctx v
vStar O hO hwd` is only *defined* once `hwd` is supplied, so `hwd` must be a hypothesis of any
statement about `C_{v,v*,O}` — exactly as `hwd` is a premise of L03-C1 for the induced `C≽`.
It is the book's implicit "arranged in a list" well-definedness proviso, a genuine external
input on `(v, v*, O, D)` (existence of the `O`-first satisfactory / `O`-last element is not
automatic for an `O`-unbounded infinite `A`), not a result disguised as a premise. The claim's
content — that `C_{v,v*,O}` satisfies Condition α — is entirely in the conclusion.

**`A ⊂ B` matches the book's glyph.** Condition α (L03-D5) is stated with the literal
proper-subset `⊂`, and the book states this very claim with `A ⊂ B` — the same glyph — so the
transcription is exact (and the strict/non-strict readings are logically equivalent, per
L03-D5's modeling note).
-/

/-- **The satisficing choice function satisfies Condition α** (Lecture 3, p. 29,
§ "The Satisficing Procedure"). For any context `(X, D)`, valuation `v : X → ℝ`, threshold
`v* = vStar`, and ordering `O` (`hO : IsCompleteOrdering O` — complete on distinct pairs,
asymmetric, transitive), whose satisficing choice function is well-defined on `D` — every
`A ∈ D` has a unique satisficing choice (`hwd`) — the satisficing choice function
`C_{v,v*,O} = satisficingChoiceFunction ctx v vStar O hO hwd` (L03-D6) satisfies Condition α
(L03-D5): shrinking a problem to a sub-problem that still contains the chosen element never
changes the choice.

The hypotheses are exactly `C_{v,v*,O}`'s definitional inputs `(ctx, v, vStar, O, hO, hwd)` —
nothing added: **no domain assumption** (no closure/richness on `D`; the book argues directly
per pair `A ⊂ B`), no finiteness, no typeclass on `X`, no strengthening of the ordering `O`.
`hwd` is the book's implicit "arranged in a list" well-definedness proviso, a genuine external
input, not a laundered premise. See the section docstring above for the full modeling
rationale. -/
theorem satisficingChoiceFunction_satisfiesConditionAlpha
    (ctx : Context X) (v : X → ℝ) (vStar : ℝ) (O : X → X → Prop)
    (hO : IsCompleteOrdering O)
    (hwd : ∀ A ∈ ctx.domain, ∃! a, IsSatisficingChoice O v vStar A a) :
    (satisficingChoiceFunction ctx v vStar O hO hwd).SatisfiesConditionAlpha := by
  -- Book argument (p. 29): `C(B)` is the satisficing choice from `B`; since `A ⊆ B` and
  -- `C(B) ∈ A`, the restriction argument (`isSatisficingChoice_of_subset`) makes it the
  -- satisficing choice from `A` too; but `A` has a *unique* satisficing choice (`hwd`) and
  -- `C(A)` is one, so they coincide. Uses none of `O`'s ordering axioms — matching the book.
  intro A B hA hB hAB hmem
  -- `C(B)` is the satisficing choice from `B` (the classical witness of `hwd B hB`).
  have spec_B : IsSatisficingChoice O v vStar B
      ((satisficingChoiceFunction ctx v vStar O hO hwd).choose B hB) :=
    (hwd B hB).exists.choose_spec
  -- Since `A ⊆ B` (from `A ⊂ B`) and `C(B) ∈ A`, it is the satisficing choice from `A` too.
  have spec_A_b : IsSatisficingChoice O v vStar A
      ((satisficingChoiceFunction ctx v vStar O hO hwd).choose B hB) :=
    isSatisficingChoice_of_subset hAB.subset hmem spec_B
  -- `C(A)` is the satisficing choice from `A`.
  have spec_A_a : IsSatisficingChoice O v vStar A
      ((satisficingChoiceFunction ctx v vStar O hO hwd).choose A hA) :=
    (hwd A hA).exists.choose_spec
  -- `A` has a unique satisficing choice, so the two agree: `C(A) = C(B)`.
  exact (hwd A hA).unique spec_A_a spec_A_b

/-!
## The satisficing choice function is rationalizable (Lecture 3, p. 30 — § "The Satisficing Proc.")

*"Without making any assumptions about the domain of such a choice function, we now show
that it can be rationalized by explicitly constructing an ordering that rationalizes it.
Let `≽` be the ordering that places the elements that satisfice (namely, the members of
`{x | v(x) ≥ v*}`) on top, ordered according to `O`. The other alternatives are placed at
the bottom, ordered according to the reversed `O`. For any set `A`, maximizing `≽` will
yield the first element (according to `O`) which is satisficing and if there aren't any
then maximization leads to the choice of the last element in `A` (according to `O`)."*

This is the book's Claim, stated in the running text on p. 30 immediately after the
Condition-α claim (L03-C2): every satisficing choice function `C_{v,v*,O}` is
*rationalizable* (L03-D4) — some preference relation `≽` on `X` induces it. It is the
culminating observation of the section: the satisficing scheme, though phrased with no
reference to a preference relation, can nonetheless be viewed *as if* the decision maker
maximizes one.

### Modeling decisions

**Hypotheses = exactly `C_{v,v*,O}`'s definitional inputs.** The claim is a one-way "the
satisficing choice function can be rationalized". Its hypotheses are precisely the inputs
that L03-D6 (`satisficingChoiceFunction`) already requires — the context `(X, D)` (`ctx`),
the valuation `v`, the threshold `vStar`, the ordering `O` with its ordering axioms
(`hO : IsCompleteOrdering O`), and the well-definedness proviso `hwd` (every `A ∈ D` has a
unique satisficing choice). Nothing is added — exactly as in L03-C2.

**No domain assumption (the book's own emphasis).** The claim opens *"Without making any
assumptions about the domain of such a choice function"* — so **no** domain condition is
imposed here: unlike the two rationalizability Propositions (L03-P1 size-≤-3 richness,
L03-P2 union-closure), this claim needs none. No closure, no richness, no finiteness, no
ordering strengthening, no typeclass on `X`. That the claim holds for an *arbitrary*
domain `D` is itself part of what it asserts.

**The witness `≽` is constructed inside the conclusion, never a premise.** The conclusion
is `C_{v,v*,O}.IsRationalizable` (L03-D4): an existential over a preference relation `≽`
on `X`, the proof that its induced choice function `C≽` is well-defined on `D`, and the
agreement `C_{v,v*,O} = C≽`. The book builds `≽` explicitly — the satisficers
`{x | v(x) ≥ v*}` placed on top ordered by `O`, the rest at the bottom ordered by the
reversed `O` — but that witness, together with its well-definedness, lives *inside* the
existential of `IsRationalizable`, never among the hypotheses. So nothing is laundered:
the entire content — existence of a rationalizing `≽` — sits in the conclusion.

**`hwd` is a genuine premise, not laundering.** `C_{v,v*,O} = satisficingChoiceFunction
ctx v vStar O hO hwd` is only *defined* once `hwd` is supplied, so `hwd` must be a
hypothesis of any statement about `C_{v,v*,O}` — exactly as in L03-C2 and as `hwd` is a
premise for the induced `C≽` results. It is the book's implicit "arranged in a list"
well-definedness proviso, a genuine external input on `(v, v*, O, D)` (existence of the
`O`-first satisfactory / `O`-last element is not automatic for an `O`-unbounded infinite
`A`), not a result disguised as a premise.
-/

-- (Internal helper, not a book item.) The book's rationalizing **strict** order `≻`
-- (p. 30): the satisficers (`vStar ≤ v x`) sit on top, ordered by `O`; the rest sit at
-- the bottom, ordered by the *reversed* `O`. `satisficingStrictRel O v vStar a b` reads
-- "`a` is strictly preferred to `b`". The reflexive closure of this relation is the
-- weak preference `≽` that rationalizes the satisficing choice function.
def satisficingStrictRel (O : X → X → Prop) (v : X → ℝ) (vStar : ℝ) : X → X → Prop :=
  fun a b =>
    (vStar ≤ v a ∧ ¬ vStar ≤ v b) ∨
    (vStar ≤ v a ∧ vStar ≤ v b ∧ O a b) ∨
    (¬ vStar ≤ v a ∧ ¬ vStar ≤ v b ∧ O b a)

-- (Internal helper, not a book item.) Extract the `O`-comparison when both endpoints
-- are satisfactory: `a ≻ b` forces `O a b`.
lemma satisficingStrictRel_pos {O : X → X → Prop} {v : X → ℝ} {vStar : ℝ} {a b : X}
    (ha : vStar ≤ v a) (hb : vStar ≤ v b) (h : satisficingStrictRel O v vStar a b) : O a b := by
  rcases h with ⟨_, hnb⟩ | ⟨_, _, hoab⟩ | ⟨hna, _, _⟩
  · exact absurd hb hnb
  · exact hoab
  · exact absurd ha hna

-- (Internal helper, not a book item.) Extract the *reversed* `O`-comparison when both
-- endpoints are unsatisfactory: `a ≻ b` forces `O b a`.
lemma satisficingStrictRel_neg {O : X → X → Prop} {v : X → ℝ} {vStar : ℝ} {a b : X}
    (ha : ¬ vStar ≤ v a) (_hb : ¬ vStar ≤ v b) (h : satisficingStrictRel O v vStar a b) :
    O b a := by
  rcases h with ⟨hsa, _⟩ | ⟨hsa, _, _⟩ | ⟨_, _, hoba⟩
  · exact absurd hsa ha
  · exact absurd hsa ha
  · exact hoba

-- (Internal helper, not a book item.) An unsatisfactory element is never strictly
-- preferred to a satisfactory one (satisficers sit strictly on top).
lemma not_satisficingStrictRel_notsat_sat {O : X → X → Prop} {v : X → ℝ} {vStar : ℝ}
    {a b : X} (ha : ¬ vStar ≤ v a) (hb : vStar ≤ v b)
    (h : satisficingStrictRel O v vStar a b) : False := by
  rcases h with ⟨hsa, _⟩ | ⟨hsa, _, _⟩ | ⟨_, hnb, _⟩
  · exact ha hsa
  · exact ha hsa
  · exact hnb hb

-- (Internal helper, not a book item.) `satisficingStrictRel` is complete on distinct
-- pairs (from `O`'s completeness, splitting on whether each endpoint satisfices).
lemma satisficingStrictRel_complete {O : X → X → Prop} {v : X → ℝ} {vStar : ℝ}
    (hO : IsCompleteOrdering O) : ∀ a b : X, a ≠ b →
      satisficingStrictRel O v vStar a b ∨ satisficingStrictRel O v vStar b a := by
  intro a b hab
  by_cases ha : vStar ≤ v a <;> by_cases hb : vStar ≤ v b
  · rcases hO.complete a b hab with h | h
    · exact Or.inl (Or.inr (Or.inl ⟨ha, hb, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hb, ha, h⟩))
  · exact Or.inl (Or.inl ⟨ha, hb⟩)
  · exact Or.inr (Or.inl ⟨hb, ha⟩)
  · rcases hO.complete a b hab with h | h
    · exact Or.inr (Or.inr (Or.inr ⟨hb, ha, h⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨ha, hb, h⟩))

-- (Internal helper, not a book item.) `satisficingStrictRel` is asymmetric (from `O`'s
-- asymmetry, splitting on whether each endpoint satisfices).
lemma satisficingStrictRel_asymm {O : X → X → Prop} {v : X → ℝ} {vStar : ℝ}
    (hO : IsCompleteOrdering O) : ∀ a b : X,
      satisficingStrictRel O v vStar a b → ¬ satisficingStrictRel O v vStar b a := by
  intro a b hab hba
  by_cases ha : vStar ≤ v a <;> by_cases hb : vStar ≤ v b
  · exact hO.asymm a b (satisficingStrictRel_pos ha hb hab) (satisficingStrictRel_pos hb ha hba)
  · exact not_satisficingStrictRel_notsat_sat hb ha hba
  · exact not_satisficingStrictRel_notsat_sat ha hb hab
  · exact hO.asymm a b (satisficingStrictRel_neg hb ha hba) (satisficingStrictRel_neg ha hb hab)

-- (Internal helper, not a book item.) `satisficingStrictRel` is transitive. Splitting on
-- whether each of `a, b, c` satisfices gives 8 cases: the all-satisfactory and
-- all-unsatisfactory cases invoke `O`'s transitivity; the four "mixed" cases have a
-- definitionally impossible hypothesis; the remaining two hold by the top/bottom split.
lemma satisficingStrictRel_trans {O : X → X → Prop} {v : X → ℝ} {vStar : ℝ}
    (hO : IsCompleteOrdering O) : ∀ a b c : X, satisficingStrictRel O v vStar a b →
      satisficingStrictRel O v vStar b c → satisficingStrictRel O v vStar a c := by
  intro a b c hab hbc
  by_cases ha : vStar ≤ v a <;> by_cases hb : vStar ≤ v b <;> by_cases hc : vStar ≤ v c
  · exact Or.inr (Or.inl ⟨ha, hc, hO.trans a b c
      (satisficingStrictRel_pos ha hb hab) (satisficingStrictRel_pos hb hc hbc)⟩)
  · exact Or.inl ⟨ha, hc⟩
  · exact (not_satisficingStrictRel_notsat_sat hb hc hbc).elim
  · exact Or.inl ⟨ha, hc⟩
  · exact (not_satisficingStrictRel_notsat_sat ha hb hab).elim
  · exact (not_satisficingStrictRel_notsat_sat ha hb hab).elim
  · exact (not_satisficingStrictRel_notsat_sat hb hc hbc).elim
  · exact Or.inr (Or.inr ⟨ha, hc, hO.trans c b a
      (satisficingStrictRel_neg hb hc hbc) (satisficingStrictRel_neg ha hb hab)⟩)

-- (Internal helper, not a book item.) Bundling the three fields: `satisficingStrictRel`
-- is a complete ordering whenever `O` is.
lemma satisficingStrictRel_isCompleteOrdering {O : X → X → Prop} {v : X → ℝ} {vStar : ℝ}
    (hO : IsCompleteOrdering O) : IsCompleteOrdering (satisficingStrictRel O v vStar) where
  complete := satisficingStrictRel_complete hO
  asymm := satisficingStrictRel_asymm hO
  trans := satisficingStrictRel_trans hO

-- (Internal helper, not a book item.) The book's rationalizing weak preference `≽`
-- (p. 30): the reflexive closure of `satisficingStrictRel`, `a ≽ b :⇔ a = b ∨ a ≻ b`.
-- Same reflexive-closure construction as `rationalizable_of_conditionAlpha_of_union_closed`
-- (`Choice.lean`), here over the already-complete `satisficingStrictRel` (no extension
-- theorem needed). A plain `def` (the relation is `Prop`-valued, not case-split on data).
def satisficingRatPref (O : X → X → Prop) (v : X → ℝ) (vStar : ℝ)
    (hO : IsCompleteOrdering O) : WeakPreference X where
  rel := fun a b => a = b ∨ satisficingStrictRel O v vStar a b
  refl := fun _ => Or.inl rfl
  complete := by
    intro a b hab
    rcases (satisficingStrictRel_isCompleteOrdering hO).complete a b hab with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  trans := by
    intro a b c hab hbc
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr ((satisficingStrictRel_isCompleteOrdering hO).trans a b c hab hbc)

-- (Internal helper, not a book item.) `≽`-antisymmetry, from asymmetry of the strict
-- part: `a ≽ b` and `b ≽ a` force `a = b`.
lemma satisficingRatPref_antisymm {O : X → X → Prop} {v : X → ℝ} {vStar : ℝ}
    (hO : IsCompleteOrdering O) : ∀ a b : X, (satisficingRatPref O v vStar hO).rel a b →
      (satisficingRatPref O v vStar hO).rel b a → a = b := by
  intro a b hab hba
  rcases hab with rfl | hab
  · rfl
  rcases hba with rfl | hba
  · rfl
  · exact absurd hba ((satisficingStrictRel_isCompleteOrdering hO).asymm a b hab)

-- (Internal helper, not a book item.) **The crux of rationalizability** (p. 30):
-- "maximizing `≽` yields the first satisficing element, or if there are none the last
-- element". Whatever the satisficing procedure selects from `A` is `≽`-best in `A`.
lemma satisficingChoice_isBestIn {O : X → X → Prop} {v : X → ℝ} {vStar : ℝ}
    (hO : IsCompleteOrdering O) {A : Set X} {a : X}
    (h : IsSatisficingChoice O v vStar A a) :
    (satisficingRatPref O v vStar hO).IsBestIn A a := by
  rcases h with ⟨_, hfirst⟩ | ⟨hempty, hlast⟩
  · -- `S(A)` nonempty: `a` is the `O`-first satisfactory element.
    obtain ⟨haA, hsa⟩ := hfirst.1
    refine ⟨haA, fun x hx => ?_⟩
    by_cases hsx : vStar ≤ v x
    · -- `x` satisfactory, so `x ∈ S(A)`: either `x = a`, or `a ≻ x` since `a` is `O`-first.
      by_cases hxa : x = a
      · exact Or.inl hxa.symm
      · exact Or.inr (Or.inr (Or.inl ⟨hsa, hsx, hfirst.2 x ⟨hx, hsx⟩ hxa⟩))
    · -- `x` unsatisfactory: the satisfactory `a` is strictly on top of it.
      exact Or.inr (Or.inl ⟨hsa, hsx⟩)
  · -- `S(A)` empty: nothing in `A` satisfices, and `a` is the `O`-last element of `A`.
    have hnsat : ∀ x ∈ A, ¬ vStar ≤ v x :=
      fun x hxA hsx => (Set.eq_empty_iff_forall_notMem.mp hempty x) ⟨hxA, hsx⟩
    refine ⟨hlast.1, fun x hx => ?_⟩
    by_cases hxa : x = a
    · exact Or.inl hxa.symm
    · exact Or.inr (Or.inr (Or.inr ⟨hnsat a hlast.1, hnsat x hx, hlast.2 x hx hxa⟩))

/-- **The satisficing choice function is rationalizable** (Lecture 3, p. 30,
§ "The Satisficing Procedure"). For any context `(X, D)`, valuation `v : X → ℝ`, threshold
`v* = vStar`, and ordering `O` (`hO : IsCompleteOrdering O` — complete on distinct pairs,
asymmetric, transitive), whose satisficing choice function is well-defined on `D` — every
`A ∈ D` has a unique satisficing choice (`hwd`) — the satisficing choice function
`C_{v,v*,O} = satisficingChoiceFunction ctx v vStar O hO hwd` (L03-D6) is rationalizable
(L03-D4): some preference relation `≽` on `X` induces it (`C_{v,v*,O} = C≽` on all of `D`).

The hypotheses are exactly `C_{v,v*,O}`'s definitional inputs `(ctx, v, vStar, O, hO, hwd)`
— nothing added: **no domain assumption** (the book states it "without making any
assumptions about the domain"; no closure/richness on `D`, unlike L03-P1 / L03-P2), no
finiteness, no typeclass on `X`, no strengthening of the ordering `O`. The witness `≽` (the
book's explicit construction — satisficers on top ordered by `O`, the rest at the bottom
ordered by the reversed `O`), its well-definedness on `D`, and the agreement `C_{v,v*,O} =
C≽` are all produced *inside* the conclusion's existential (`IsRationalizable`), never
assumed — so nothing is laundered into a premise. `hwd` is the book's implicit "arranged in
a list" well-definedness proviso, a genuine external input. See the section docstring above
for the full modeling rationale. -/
theorem satisficingChoiceFunction_isRationalizable
    (ctx : Context X) (v : X → ℝ) (vStar : ℝ) (O : X → X → Prop)
    (hO : IsCompleteOrdering O)
    (hwd : ∀ A ∈ ctx.domain, ∃! a, IsSatisficingChoice O v vStar A a) :
    (satisficingChoiceFunction ctx v vStar O hO hwd).IsRationalizable := by
  -- Rationalize by the explicit `≽` of p. 30 (`satisficingRatPref`): the reflexive
  -- closure of `satisficingStrictRel` (satisficers on top by `O`, the rest at the bottom
  -- by reversed `O`). Its `≽`-best element in each `A` is exactly the satisficing choice
  -- (`satisficingChoice_isBestIn`), and `≽`-best elements are unique (antisymmetry), so
  -- `C_{v,v*,O} = C≽` on all of `D`. Same closing skeleton as the L03 rationalizability
  -- Propositions (`Choice.lean`).
  let w := satisficingRatPref O v vStar hO
  -- The satisficing choice from `A` is `≽`-best in `A`.
  have hbest : ∀ (A : Set X) (hA : A ∈ ctx.domain),
      w.IsBestIn A ((satisficingChoiceFunction ctx v vStar O hO hwd).choose A hA) :=
    fun A hA => satisficingChoice_isBestIn hO (hwd A hA).exists.choose_spec
  -- `≽`-best elements are unique (antisymmetry of `≽`).
  have huniq : ∀ (A : Set X) (a b : X), w.IsBestIn A a → w.IsBestIn A b → a = b := by
    intro A a b ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    exact satisficingRatPref_antisymm hO a b (ha2 b hb1) (hb2 a ha1)
  -- Well-definedness of `C≽` on `D`: a unique `≽`-best element for every `A ∈ D`.
  have hwd' : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a := by
    intro A hA
    exact ⟨_, hbest A hA, fun b hb => huniq A b _ hb (hbest A hA)⟩
  -- `C_{v,v*,O} = C≽` on `D`: both are the unique `≽`-best element of each problem.
  refine ⟨w, hwd', ?_⟩
  intro A hA
  have h2 : w.IsBestIn A ((inducedChoiceFunction ctx w hwd').choose A hA) :=
    (hwd' A hA).exists.choose_spec
  exact (hwd' A hA).unique (hbest A hA) h2

end Rubinstein.Lecture03

namespace Rubinstein.Lecture03

open Rubinstein.Lecture01

variable {X : Type*}

/-- **`a` maximizes `f` over the menu `A`** (Problem Set 3, Problem 5). `IsArgmax f A a`
holds when `a ∈ A` and `f x ≤ f a` for every `x ∈ A` — `a` attains the maximum of the
real-valued `f` over `A` (the book's "maximizer of `u`/`v` over `A`"). The order lives on
the codomain `ℝ`, so no typeclass is imposed on `X`; a one-to-one `f` makes the maximizer
unique when it exists (on a finite nonempty menu it does). -/
def IsArgmax (f : X → ℝ) (A : Set X) (a : X) : Prop :=
  a ∈ A ∧ ∀ x ∈ A, f x ≤ f a

end Rubinstein.Lecture03
