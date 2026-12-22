-- Modified source slice of FormalEcon 0747db1a64949b3b1d744fa76eb46898fca7d518 (Apache-2.0).
-- Selected statements below are propositions, not assumed theorems.
/-
Lecture 4 — Consumer Preferences: differentiable preferences.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the subsection *Differentiable Preferences* of Lecture 4
(printed p. 61, PDF p. 71). Rubinstein gives a non-calculus, purely order-theoretic
account of differentiability. A decision maker at a bundle `x` holds a vector of
**subjective values** `v(x) ∈ ℝ^K₊`, and judges a *move in direction `d`* to be an
improvement iff the value-weighted change `d · v(x) = Σ_k d_k v(x)_k` is strictly
positive. The set of **feasible** directions the value function `v` deems improving is

> `D_v(x) = { d | d · v(x) > 0 }`  (the **value-vector evaluation set**, taken over the
> feasible directions per the book's p. 61 standing convention on moves),

the first object of the block. It is the concrete side against which the
preference-driven improvement set `D_≽(x)` is compared: a preference `≽` is
*differentiable at `x`* when `D_≽(x) = D_v(x)` for some value function `v`. This is
its own concept — the differentiable-preferences block, distinct from monotonicity /
continuity / convexity / Λ-convexity / algebraic-linear-orderings — so it lives in
its own concept file (CLAUDE.md §2.3, §3.1 — grow on demand).

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture04.AlgebraicLinearOrdering`
supplies the dot product `linearValue` (`v·x = Σ_k v_k x_k`, printed p. 56) reused
here to write `d · v(x)`, and transitively the commodity space `nonnegOrthant K`
(the standing `X = ℝ^K₊`, `L04-D1`) with the `Finset` big-operator `∑` and the
real-number arithmetic — no bare `import Mathlib`. `Rubinstein.Lecture04.Convexity`
supplies `IsStrictlyConvex` (`L04-D8`), `IsConvex3` (`L04-D7`) and — transitively via
`Monotonicity` — `IsMonotone` (`L04-D1`) / `IsStronglyMonotone` (`L04-D2`);
`Rubinstein.Lecture04.Continuity` supplies `IsContinuous` (`L04-D4`). These carry the
preference-property vocabulary of the four `D_≿(x)` remarks (`L04-C11`). The
dependencies run one way (p. 56 / p. 49 / p. 52 precede p. 62; nothing imports
`Differentiability`, so it is a sink; CLAUDE.md §3.3).

This file also closes the block with the **Claim** (printed p. 63, PDF p. 73): a
preference `≿` represented by a **differentiable, strongly monotonic, quasi-concave**
utility function `u` is itself **differentiable** (`L04-C12`,
`isDifferentiable_of_represents_differentiable_stronglyIncreasing_quasiconcave`). Its
utility-side vocabulary reuses `Represents` (`L02-D1`, via `Convexity`'s transitive
`Rubinstein.Lecture02.Utility` import — no new import) for "`u` represents `≿`" and
`IsQuasiconcaveOnOrthant` (`L04-C3`, `Convexity.lean`) for "`u` quasi-concave"; it adds
the utility-side "strongly increasing" and "differentiable" predicates in the § below.
The book's directional-derivative differentiability is rendered as an **explicit ε-δ
limit** of the difference quotient (matching the file's explicit-formula convention —
the Euclidean distance in `L04-D3`/`L04-D4`, the value `linearValue`, are likewise
explicit) rather than Mathlib's `fderiv`/`gradient`, which would force an
inner-product/normed structure on the orthant carrier; so **no calculus import** is
added.
-/

import Rubinstein.Lecture04.AlgebraicLinearOrdering
import Rubinstein.Lecture04.Convexity
import Rubinstein.Lecture04.Continuity

namespace Rubinstein.Lecture04

open Rubinstein.Lecture01
open Rubinstein.Lecture02

variable {K : ℕ}

/-!
## The value-vector evaluation set `D_v(x)` (Lecture 4, printed p. 61, PDF p. 71)

The book (printed p. 61, subsection *Differentiable Preferences*):

> Given the function `v : X → ℝ^K₊`, define `D_v(x) = { d | d · v(x) > 0 }` to be the
> set of directions that the consumer considers to be improvements relative to `x`
> according to the above evaluation.

Here `v(x) ∈ ℝ^K₊` is the decision maker's vector of subjective commodity values at
the bundle `x`, and a move in direction `d` is deemed an improvement exactly when its
value-weighted change `d · v(x) = Σ_k d_k v(x)_k` is **strictly** positive.

### The direction `d` ranges over all of `ℝ^K` (not the orthant)

The book writes no domain for `d` in this set-builder, but the parallel object on the
next page, `D_≽(x)` (the preference-driven improvement set), takes `d ∈ ℝ^K` with
negative components explicitly admitted, and differentiability is stated as the
*equality* `D_≽(x) = D_v(x)` — so for that equality to typecheck, `d` here ranges over
the **full** real coordinate space `ℝ^K = Fin K → ℝ`, **not** the nonnegative orthant.
Negative components are essential (a direction can decrease some commodities). Hence
`D_v(x) : Set (Fin K → ℝ)`.

### Feasibility restriction: the half-space intersected with the feasible-direction cone

The book states, **inside this very paragraph** (printed p. 61), a **standing convention
on moves** — *"when referring to a move from `x` in the direction `d` it is always
assumed that the move is feasible in the sense that `x + εd ∈ X` for small enough
`ε > 0`"*. The word *"always"* makes it a global convention, and it is stated in the `D_v`
paragraph itself — **before `D_≿` is even introduced** — governing exactly the phrase this
set is built on: `D_v(x)` is defined as *"the set of directions that the consumer considers
to be improvements relative to `x` according to the above evaluation"*, and "the above
evaluation" is the move-evaluation procedure that carries this feasibility convention. So
the book's `D_v(x)` is **not** the raw open half-space: it is the set of **feasible**
directions with `d · v(x) > 0` — the half-space `{ d | d · v(x) > 0 }` **intersected with
the feasible-direction cone** `{ d | IsFeasibleDirection x d }`.

At an **interior** bundle `x` (all `xₖ > 0`) every direction is feasible for small `ε`, so
the restriction is vacuous and `D_v(x)` coincides with the raw half-space. The two readings
**diverge only on the boundary** of `X = ℝ^K₊` (some `xₖ = 0`): there a direction pointing
out of the orthant (`dₖ < 0` at a coordinate `k` with `xₖ = 0`) is infeasible and is
**excluded** from `D_v(x)`. This is precisely what makes the downstream equality
`D_≿(x) = D_v(x)` (`L04-D19`) and the Claim `L04-C12` hold at **every** `x ∈ X`, boundary
included: `D_≿(x)` is itself a subset of the feasible-direction cone (an infeasible `d` can
never be an improvement direction — a move that leaves `X` is not an improvement), so for
the two sets to be equal at a boundary bundle `D_v(x)` must carry the same restriction. The
feasibility is rendered by `IsFeasibleDirection` (below), which is **the same feasibility
notion `D_≿(x)` uses** (the `x + λd ∈ X` witness folded into `L04-D18`'s `IsImprovement`
per `λ`), so `D_v(x)` and `D_≿(x)` are of the same kind and can be compared for equality.

### Strict `> 0`; no nonzero condition on `v(x)`

The inequality is **strict** (`> 0`, verified against the rendered page — an improving
direction must give a *positive* value change, not merely non-negative). No condition
`v(x) ≠ 0` is imposed: the book's own `min{·}` example has `v((5,3,8,6)) = (0,1,0,0)`,
a value vector with zero components, and if `v(x) = 0` then `D_v(x) = ∅` — a faithful
degenerate reading, not a defect.

### The dot product `d · v(x)` reuses `linearValue`

`d · v(x) = Σ_k d_k v(x)_k` is the standard Euclidean inner product, exactly
`linearValue d (v x)` (`AlgebraicLinearOrdering.lean`, printed p. 56): `linearValue`'s
first argument is a raw vector `Fin K → ℝ` (here the **direction** `d`) and its second
is a bundle `↥(nonnegOrthant K)` (here the **value vector** `v x`). The dot product is
symmetric in meaning, so `linearValue d (v x) = Σ_k d_k (v x)_k = d · v(x)`.

### Encoding of the value function `v` — codomain `↥(nonnegOrthant K)`

The book's `v : X → ℝ^K₊` maps each bundle to a **nonnegative** vector; we render its
codomain as `↥(nonnegOrthant K)` (nonnegativity carried in the type, `L04-D1`), exactly
mirroring `X → ℝ^K₊`. This is faithful — it is `v`'s book type, not an added premise —
and it is what keeps the downstream differentiability definition faithful: there `v` is
existentially quantified (`∃ v : X → ℝ^K₊, D_≽(x) = D_v(x)`), so the nonnegativity must
live on `v`'s type; dropping it would enlarge that existential (more candidate `v`'s)
and weaken differentiability. The set-builder itself does not consume `v(x) ≥ 0` — it is
carried solely because it is `v`'s type. `K : ℕ` is a free datum (no `K ≥ 1`), matching
the sibling L04 definitions.
-/

/-- **Feasible direction** at a bundle (Lecture 4, printed p. 61, PDF p. 71 — the book's
standing convention on moves). *(Internal statement-vocabulary for `valueEvalSet`, not
itself a book Definition — like `HasGradientField`; unregistered per CLAUDE.md §2.8.)* A
direction `d : ℝ^K = Fin K → ℝ` is **feasible** at `x` iff a small move from `x` along `d`
stays in the commodity space `X = ℝ^K₊`: there is `λ* > 0` such that for every
`λ ∈ (0, λ*)` (open both ends) the shifted bundle `x + λd` lies in `X`
(`x.val + λ • d ∈ nonnegOrthant K`). This is exactly the book's p. 61 convention —
*"when referring to a move from `x` in the direction `d` it is always assumed that the
move is feasible in the sense that `x + εd ∈ X` for small enough `ε > 0`"*.

It is deliberately **the same feasibility notion `D_≿(x)` uses**: the feasibility content
of `d ∈ improvementDirSet w x` (`L04-D18`) is precisely this threshold-existential —
`IsImprovementDirection` posts a `λ* > 0` with, for every `λ ∈ (0, λ*)`,
`IsImprovement x (λ • d)`, and `IsImprovement` folds `x + λ • d ∈ nonnegOrthant K` into its
own existential — so `d ∈ improvementDirSet w x → IsFeasibleDirection x d`. Both
`improvementDirSet w x` and `valueEvalSet v x` are therefore subsets of
`{ d | IsFeasibleDirection x d }` and are of the same kind, which is what lets the
downstream equality `D_≿(x) = D_v(x)` (`L04-D19`) hold at boundary bundles. Geometrically
`IsFeasibleDirection x d` is the tangent cone of the orthant at `x`: it holds iff `dₖ ≥ 0`
at every coordinate `k` with `xₖ = 0` (at an interior `x` every `d` is feasible; at a
boundary `x` only the inward/tangent directions are). See the section docstring for the
full rationale. -/
def IsFeasibleDirection (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ) : Prop :=
  ∃ lamStar : ℝ, 0 < lamStar ∧ ∀ lam : ℝ, 0 < lam → lam < lamStar →
    x.val + lam • d ∈ nonnegOrthant K

/-- The **value-vector evaluation set** `D_v(x)` (Lecture 4, printed p. 61, PDF p. 71).
For a value function `v : X → ℝ^K₊` and a bundle `x`, `D_v(x)` is the set of **feasible
directions** `d` whose value-weighted change `d · v(x) = Σ_k d_k v(x)_k` is **strictly**
positive — the directions the decision maker deems improvements at `x` according to the
subjective values `v(x)`. It is the book's `{ d | d · v(x) > 0 }` **intersected with the
feasible-direction cone** `{ d | IsFeasibleDirection x d }`, per the p. 61 standing
convention that a move `x + εd` is always assumed feasible for small `ε > 0`.

The direction `d` ranges over the **full** real coordinate space `ℝ^K = Fin K → ℝ`
(negative components admitted — needed for the downstream equality with the
preference-driven `D_≿(x)`), so the result is a `Set (Fin K → ℝ)`. The **feasibility
restriction** (`IsFeasibleDirection x d`) is vacuous at an interior `x` and bites only on
the boundary of `X = ℝ^K₊`, where an out-of-orthant direction is excluded — this is the
same feasibility notion `D_≿(x)` carries (`L04-D18`), so the two sets can be equated at
every `x ∈ X` (`L04-D19`, `L04-C12`). The inequality is strict (`> 0`), and no `v(x) ≠ 0`
is imposed (if `v(x) = 0` then `D_v(x) = ∅`). The dot product `d · v(x)` reuses
`linearValue` (printed p. 56), with `d` in the raw-vector slot and `v x` in the bundle
slot. See the section docstring for the full encoding rationale (direction domain,
feasibility restriction, strictness, and the codomain of `v`). -/
def valueEvalSet (v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K)) (x : ↥(nonnegOrthant K)) :
    Set (Fin K → ℝ) :=
  { d | IsFeasibleDirection x d ∧ 0 < linearValue d (v x) }

/-!
## Improvement, improvement direction, and `D_≿(x)` (Lecture 4, printed p. 62, PDF p. 72)

The book (printed p. 62, heading *Improving directions under a preference relation `≿`
at `x`*):

> We say that the vector `z ∈ ℝ^K` is an **improvement** at the bundle `x` if
> `x + z ≻ x`. We say that `d ∈ ℝ^K` is an **improvement direction** at `x` if any
> small move from `x` in the direction `d` is an improvement, that is, there is some
> `λ* > 0` such that for all `λ* > λ > 0` the vector `λd` is an improvement. Let
> `D_≿(x)` be the set of all improvement directions at `x`.

Three linked definitions: the **improvement** predicate (`IsImprovement`), the
**improvement direction** predicate (`IsImprovementDirection`, which literally reuses
the improvement predicate on `λd`), and the **improvement-direction set** `D_≿(x)`
(`improvementDirSet`) — the direct preference-driven counterpart of `valueEvalSet`
(`D_v(x)`) above, against which differentiability compares it (`D_≿(x) = D_v(x)`,
`L04-D19`).

### The directions `z, d` range over all of `ℝ^K` (not the orthant)

The book writes `z ∈ ℝ^K` and `d ∈ ℝ^K` with no domain restriction — negative
components are explicitly admitted (a direction can *decrease* some commodities), so
`z, d : Fin K → ℝ`, the full real coordinate space. This is exactly the domain of
`valueEvalSet`'s directions, so `improvementDirSet x : Set (Fin K → ℝ)` has the **same
type** as `valueEvalSet v x` — required for the downstream equality `D_≿(x) = D_v(x)`
(`L04-D19`) to typecheck.

### Feasibility folded into the strict comparison (the key modeling call)

`x + z ≻ x` compares two bundles, but `≻` (`w.Strict`) lives on the commodity space
`↥(nonnegOrthant K)`, whereas `x + z` (`x.val + z`, ordinary vector addition in
`Fin K → ℝ`) may leave the orthant for a general `z ∈ ℝ^K`. The book's global
convention on moves — printed p. 61, verbatim: *"(When referring to a move from x in
the direction d it is always assumed that the move is feasible in the sense that
x + εd ∈ X for small enough ε > 0)"* — makes feasibility part of what "`x + z ≻ x`"
asserts. We render this by
**folding feasibility into the strict comparison**: `z` is an improvement at `x` iff
`x + z` **is in the orthant** *and* the packaged bundle is strictly preferred to `x`,

> `IsImprovement w x z  :=  ∃ h : x.val + z ∈ nonnegOrthant K, w.Strict ⟨x.val + z, h⟩ x`.

So a `z` that carries `x` out of `X` is simply *not* an improvement (the existential
fails), and no separate feasibility side condition is needed. This is the extractor's
primary reading (a) (strict-comparison-carries-feasibility), consistent with the book's
standing convention on moves quoted above (printed p. 61); reading (b) (feasibility as
a separate side condition) coincides with it whenever `≻` off `X` is false/undefined,
which it is here (`w.Strict` only relates bundles of `X`). *(Not to be confused with a
third reading, feasibility as a **presupposition** — a guard `∀ h : x + z ∈ X, …` in
place of the asserted `∃ h`. That one is **not** content-neutral at boundary bundles,
and the asserted rendering used here is the literal transcription of the printed
clause: the convention says the move **is** feasible, not that the claim lapses when it
is not.)*

An **improvement direction** `d` then reuses this predicate verbatim on `λd`: there is
`λ* > 0` such that for every `λ ∈ (0, λ*)` (the interval open at both ends, `0 < λ` and
`λ < λ*`), `λd` is an improvement — `w.IsImprovement x (λ • d)`. Feasibility is thereby
folded in *per `λ`*: for each such `λ`, `x + λd` must both lie in `X` and be strictly
preferred, and the content of the definition is that some `λ*` makes this hold
throughout `(0, λ*)`. `λd` is scalar multiplication `λ • d` in `Fin K → ℝ`
(`(λ • d) k = λ * d k`).

### No monotonicity / convexity / continuity here

Definitions (1)–(3) impose **nothing** beyond `≿` being a preference (`WeakPreference`,
carried by the input's type) — `D_≿(x)` is well-defined for **any** preference. The
book's four "Note that" observations (ray-closure of `D_≿(x)`; strict-convexity ⇒ every
improvement is a direction; strong-monotonicity + continuity + convexity ⇒ the same;
monotonicity ⇒ `d ∈ D_≿(x)` when every `dₖ > 0`) are the **separate** Claim `L04-C11`,
not part of these definitions, so no such hypothesis appears.

### Carrier and `K`

`K : ℕ` is a free datum (no `K ≥ 1`), matching the sibling L04 definitions and
`valueEvalSet`.
-/

/-- **Improvement** at a bundle (Lecture 4, printed p. 62, PDF p. 72). A vector
`z : ℝ^K = Fin K → ℝ` is an **improvement** at `x` iff `x + z ≻ x` — the bundle `x`
shifted by `z` is feasible (stays in the commodity space `X = ℝ^K₊`) *and* strictly
preferred to `x`. The direction `z` ranges over the **full** `ℝ^K` (negative components
admitted). Feasibility is **folded into** the strict comparison: the existential
witness `h` asserts `x + z ∈ X`, and the packaged bundle `⟨x.val + z, h⟩ : ↥(nonnegOrthant K)`
is compared to `x` by the induced strict `w.Strict` (`≻`, `L01`). A `z` carrying `x`
out of `X` is not an improvement (the existential fails). See the section docstring for
the modeling rationale (the book's standing convention on moves, printed p. 61, quoted
verbatim there; reading (a)). No monotonicity/convexity/continuity is imposed. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsImprovement {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (x : ↥(nonnegOrthant K)) (z : Fin K → ℝ) : Prop :=
  ∃ h : x.val + z ∈ nonnegOrthant K, w.Strict ⟨x.val + z, h⟩ x

/-- **Improvement direction** at a bundle (Lecture 4, printed p. 62, PDF p. 72). A
vector `d : ℝ^K = Fin K → ℝ` is an **improvement direction** at `x` iff *any small move
from `x` in the direction `d` is an improvement* — there is some `λ* > 0` such that for
all `λ ∈ (0, λ*)` (open both ends: `0 < λ` and `λ < λ*`) the vector `λd` is an
improvement at `x` (`w.IsImprovement x (λ • d)`, which itself folds in feasibility of
`x + λd` per `λ`). This literally reuses the improvement predicate on `λd = λ • d`
(scalar multiplication in `Fin K → ℝ`), exactly as the book composes definition (1) into
definition (2). The direction `d` ranges over the **full** `ℝ^K`. See the section
docstring for the modeling rationale. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsImprovementDirection {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ) : Prop :=
  ∃ lamStar : ℝ, 0 < lamStar ∧ ∀ lam : ℝ, 0 < lam → lam < lamStar → w.IsImprovement x (lam • d)

/-- The **improvement-direction set** `D_≿(x)` (Lecture 4, printed p. 62, PDF p. 72):
the set of all improvement directions at `x`, `D_≿(x) = { d | d is an improvement
direction at x }`. This is the direct preference-driven counterpart of `valueEvalSet`
(`D_v(x)`): a `Set (Fin K → ℝ)` (the **same** type as `valueEvalSet v x`, directions
ranging over the full `ℝ^K`), so the downstream differentiability equality
`D_≿(x) = D_v(x)` (`L04-D19`) typechecks. Well-defined for **any** preference `w` — the
"Note that" observations (`L04-C11`) that add monotonicity/convexity/continuity are
separate and impose nothing here. See the section docstring for the full rationale. -/
def improvementDirSet (w : WeakPreference ↥(nonnegOrthant K)) (x : ↥(nonnegOrthant K)) :
    Set (Fin K → ℝ) :=
  { d | w.IsImprovementDirection x d }

/-!
## The four "Note that" remarks on `D_≿(x)` (Lecture 4, printed p. 62, PDF p. 72)

Immediately after defining improvement / improvement direction / `D_≿(x)`, the book
records four observations ("Note that:"):

> 1. If `d ∈ D_≿(x)`, then `λd ∈ D_≿(x)` for any `λ > 0`.
> 2. If the preferences are strictly convex, then any improvement is also an
>    improvement direction.
> 3. If the preferences satisfy strong monotonicity, continuity, and convexity, then
>    any improvement is also an improvement direction.
> 4. Monotonicity implies that `d ∈ D_≿(x)` for any `d` such that `dₖ > 0` for all `k`.

These are four separate **Claims** (`L04-C11`) about the already-defined `D_≿(x)`,
each with a proof — distinct from the three definitions above, which impose nothing on
`≿`. Each remark's hypotheses are surfaced honestly as the theorem's premises, and
`K : ℕ` stays a free datum (no `K ≥ 1`), matching the sibling L04 items.

### "any improvement is also an improvement direction" — same vector in both roles

Remarks (2) and (3) read *"any improvement is also an improvement direction"*: the
**same** vector `z`/`d` that is an improvement at `x` (`w.IsImprovement x z`,
`x + z ≻ x`) is asserted to be an improvement direction (`z ∈ D_≿(x)`,
`w.IsImprovementDirection x z`) — one vector playing both roles, **not** a claim about
`D_≿(x)` being nonempty. So the conclusion is the set membership `z ∈ improvementDirSet
w x`, i.e. `{z | x + z ≻ x} ⊆ D_≿(x)`.

### Remark (3)'s "convexity" is rendered as `IsConvex3` (the upper-contour form)

The book writes an unqualified "convexity"; its own proof of (3) uses the **upper
contour** reading — `z ≿ x` and `x ≿ x` give `λz + (1 − λ)x ≿ x` — which is exactly
`IsConvex3` (`L04-D7`, "`AsGoodAs(y)` is convex"). The three convexity notions
`IsConvex1`/`IsConvex2`/`IsConvex3` are **unconditionally equivalent** for any
`WeakPreference` (`L04-C2`, `isConvex_tfae`), so pinning `IsConvex3` is interchangeable
with the book's unqualified "convexity" — neither stronger nor weaker — and picks the
form the argument actually invokes. Remark (2) uses the separate, strictly stronger
`IsStrictlyConvex` (`L04-D8`), not a convexity form.

### Remark (4) uses **plain** monotonicity, not strong

Remark (4) is stated for `IsMonotone` (`L04-D1`, plain) — its strict clause (`∀k, xₖ >
yₖ ⇒ x ≻ x + λd`... i.e. strict-in-every-coordinate dominance) is exactly what a
strictly-positive `d` supplies (`(x + λd)ₖ = xₖ + λdₖ > xₖ` for every `k`, any `λ > 0`).
It carries **no** hypothesis that `d` is an improvement, and `IsStronglyMonotone`
(`L04-D2`) is **not** assumed here (the book writes "Monotonicity", not strengthened).

### Feasibility

Feasibility of the shifted bundles is folded into `IsImprovement` (the `x + z ∈ X`
existential, § above) and reused verbatim — no separate feasibility premise is added.
For (2)/(3) the intermediate `x + λz = λ(x + z) + (1 − λ)x` remains in the orthant as a
convex combination of `x + z ∈ X` (carried by the improvement's own feasibility witness)
and `x ∈ X` (orthant convexity), a fact discharged inside the proof, not a hypothesis.
-/

/-- **Remark 1 — ray closure of `D_≿(x)`** (Lecture 4, printed p. 62, PDF p. 72). If
`d` is an improvement direction at `x` (`d ∈ D_≿(x)`) then so is `λd` for every scalar
`λ > 0`: `λ • d ∈ improvementDirSet w x`. Scaling a direction by a positive factor
preserves membership in `D_≿(x)` (the set is a union of open rays through the origin).
Holds for **any** preference `w` — no monotonicity/convexity/continuity is assumed
(`λ • d` is scalar multiplication in `Fin K → ℝ`). See the section docstring and ledger
`L04-C11` for the encoding. -/
theorem smul_mem_improvementDirSet {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (x : ↥(nonnegOrthant K))
    (d : Fin K → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hd : d ∈ improvementDirSet w x) :
    lam • d ∈ improvementDirSet w x := by
  -- `hd` gives a threshold `lamStar` for `d`; the threshold for `lam • d` is
  -- `lamStar / lam`. For `0 < ν < lamStar / lam`, `ν • (lam • d) = (ν * lam) • d`
  -- is an improvement because `ν * lam < lamStar` and `0 < ν * lam`.
  obtain ⟨lamStar, hlamStar, hforall⟩ := hd
  refine ⟨lamStar / lam, div_pos hlamStar hlam, ?_⟩
  intro ν hν0 hνlt
  have hμlt : ν * lam < lamStar := by
    rw [lt_div_iff₀ hlam] at hνlt
    exact hνlt
  rw [smul_smul]
  exact hforall (ν * lam) (mul_pos hν0 hlam) hμlt

/-- **Remark 2 — strict convexity makes every improvement a direction** (Lecture 4,
printed p. 62, PDF p. 72). If `w` (`≿`) is **strictly convex** (`IsStrictlyConvex`,
`L04-D8`) then any improvement `z` at `x` (`w.IsImprovement x z`, `x + z ≻ x`) is also an
improvement direction: `z ∈ improvementDirSet w x`. The **same** vector `z` plays both
roles (not a nonemptiness claim). The book's witness is `λ* = 1`, using
`x + λz = λ(x + z) + (1 − λ)x`. See the section docstring and ledger `L04-C11` for the
encoding — in particular that `z` is the same vector in both roles and that feasibility
is carried by `IsImprovement`. -/
theorem improvement_mem_improvementDirSet_of_strictlyConvex {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (hconv : w.IsStrictlyConvex)
    (x : ↥(nonnegOrthant K)) (z : Fin K → ℝ) (hz : w.IsImprovement x z) :
    z ∈ improvementDirSet w x := by
  -- `hz` gives `x + z ≻ x`. Witness `λ* = 1`; for `0 < lam < 1`, the shifted bundle
  -- `x + lam·z = lam·(x + z) + (1 − lam)·x` is the convex combination of `x + z` and
  -- `x`, both `≿ x`, with `x + z ≠ x` — so strict convexity gives `x + lam·z ≻ x`.
  obtain ⟨hxz, hstrict⟩ := hz
  refine ⟨1, one_pos, ?_⟩
  intro lam hlam0 hlam1
  have hcoord : ∀ k, (x.val + lam • z) k = lam * (x.val + z) k + (1 - lam) * x.val k := by
    intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hfeas : x.val + lam • z ∈ nonnegOrthant K := by
    intro k
    rw [hcoord k]
    exact add_nonneg (mul_nonneg hlam0.le (hxz k)) (mul_nonneg (by linarith) (x.property k))
  refine ⟨hfeas, ?_⟩
  have hne : (⟨x.val + z, hxz⟩ : ↥(nonnegOrthant K)) ≠ x := by
    intro h
    rw [h] at hstrict
    exact WeakPreference.Strict.irrefl w x hstrict
  have hshift : (⟨x.val + lam • z, hfeas⟩ : ↥(nonnegOrthant K))
      = convexCombination lam hlam0.le hlam1.le ⟨x.val + z, hxz⟩ x := by
    apply Subtype.ext
    funext k
    simp only [convexCombination, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hshift]
  exact hconv ⟨x.val + z, hxz⟩ x x lam hlam0 hlam1 hstrict.1 (w.refl x) hne

/-- (Internal helper, not a book item.) Under strong monotonicity, if `x + d ≻ x`
then some coordinate of `x + d` is strictly positive. If all coordinates were `≤ 0`,
orthant-membership forces them all `= 0`, so `x` weakly dominates `x + d`
coordinatewise; then either `x = x + d` (contradicting `x + d ≻ x` by irreflexivity)
or `x ≻ x + d` by strong monotonicity — either way `w.rel x (x+d)` holds, contradicting
the strict `¬ w.rel x (x+d)`. -/
theorem aux_improvement_exists_pos_coord {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (hmono : w.IsStronglyMonotone)
    (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ) (hxd : x.val + d ∈ nonnegOrthant K)
    (hstrict : w.Strict ⟨x.val + d, hxd⟩ x) :
    ∃ k, 0 < (x.val + d) k := by
  by_contra hcon
  have hle : ∀ k, (x.val + d) k ≤ 0 := fun k => not_lt.mp (not_exists.mp hcon k)
  have hdom : ∀ k, x.val k ≥ (⟨x.val + d, hxd⟩ : ↥(nonnegOrthant K)).val k := by
    intro k
    change x.val k ≥ (x.val + d) k
    have hz : (x.val + d) k = 0 := le_antisymm (hle k) (hxd k)
    rw [hz]; exact x.property k
  have hrel : w.rel x (⟨x.val + d, hxd⟩ : ↥(nonnegOrthant K)) := by
    by_cases hxeq : x = (⟨x.val + d, hxd⟩ : ↥(nonnegOrthant K))
    · rw [← hxeq]; exact w.refl x
    · exact (hmono x ⟨x.val + d, hxd⟩ hdom hxeq).1
  exact hstrict.2 hrel

/-- (Internal helper, not a book item.) The analytic kernel of Remark 3. Given an
improvement `x + d ≻ x` under strong monotonicity and continuity, continuity produces
a bundle `z` strictly preferred to `x` and coordinatewise dominated by `x + d` (with
strict domination at some coordinate). The witness is `z = (1 − t)·(x + d)` for a small
`t ∈ (0, 1)`: coordinatewise domination is immediate from `x + d ∈ ℝ^K₊` and `t > 0`
(strict where `x + d` is positive, from `aux_improvement_exists_pos_coord`); and
`z ≻ x` follows from continuity at `x + d ≻ x`, since `d(z, x + d) = t·‖x + d‖` and
`d(x, x) = 0` can both be made `< ε` by shrinking `t`. -/
theorem aux_exists_separating_point {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsStronglyMonotone) (hcont : w.IsContinuous)
    (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ) (hxd : x.val + d ∈ nonnegOrthant K)
    (hstrict : w.Strict ⟨x.val + d, hxd⟩ x) :
    ∃ z : ↥(nonnegOrthant K), w.Strict z x ∧
      (∀ k, z.val k ≤ (x.val + d) k) ∧ (∃ k, z.val k < (x.val + d) k) := by
  -- (3b) some coordinate of `x + d` is strictly positive.
  obtain ⟨k₀, hk₀⟩ := aux_improvement_exists_pos_coord w hmono x d hxd hstrict
  -- The (squared) Euclidean norm of `x + d` is positive, so `N = ‖x + d‖ > 0`.
  have hSpos : 0 < ∑ k, ((x.val + d) k) ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, pow_pos hk₀ 2⟩
  set N := Real.sqrt (∑ k, ((x.val + d) k) ^ 2) with hNdef
  have hN : 0 < N := Real.sqrt_pos.mpr hSpos
  have hNne : N ≠ 0 := ne_of_gt hN
  -- Continuity at the strict pair `x + d ≻ x`.
  obtain ⟨ε, hε, hball⟩ := hcont ⟨x.val + d, hxd⟩ x hstrict
  -- A small shrink factor `t ∈ (0, 1)` with `t·N < ε`.
  set t := min (1/2) (ε / (2 * N)) with htdef
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (mul_pos (by norm_num) hN))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htN : t * N < ε := by
    have ht_le : t ≤ ε / (2 * N) := min_le_right _ _
    have hmul : ε / (2 * N) * N = ε / 2 := by
      field_simp
    calc t * N ≤ ε / (2 * N) * N := mul_le_mul_of_nonneg_right ht_le hN.le
      _ = ε / 2 := hmul
      _ < ε := by linarith
  -- The separating point `z = (1 − t)·(x + d)`.
  have hzmem : (fun k => (1 - t) * (x.val + d) k) ∈ nonnegOrthant K := fun k =>
    mul_nonneg (by linarith) (hxd k)
  refine ⟨⟨fun k => (1 - t) * (x.val + d) k, hzmem⟩, ?_, ?_, ?_⟩
  · -- (i) `z ≻ x` from continuity: both distances are below `ε`.
    have hsum : (∑ k, ((⟨fun k => (1 - t) * (x.val + d) k, hzmem⟩ : ↥(nonnegOrthant K)).val k
        - (⟨x.val + d, hxd⟩ : ↥(nonnegOrthant K)).val k) ^ 2)
        = t ^ 2 * ∑ k, ((x.val + d) k) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change ((1 - t) * (x.val + d) k - (x.val + d) k) ^ 2 = t ^ 2 * ((x.val + d) k) ^ 2
      ring
    have hdist : Real.sqrt (∑ k, ((⟨fun k => (1 - t) * (x.val + d) k, hzmem⟩ :
        ↥(nonnegOrthant K)).val k - (⟨x.val + d, hxd⟩ : ↥(nonnegOrthant K)).val k) ^ 2)
        = t * N := by
      rw [hsum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le, hNdef]
    refine hball ⟨fun k => (1 - t) * (x.val + d) k, hzmem⟩ x ⟨?_, ?_⟩
    · rw [hdist]; exact htN
    · have hz0 : (∑ k, (x.val k - x.val k) ^ 2) = 0 := by
        apply Finset.sum_eq_zero; intro k _; simp
      rw [hz0, Real.sqrt_zero]; exact hε
  · -- (ii) coordinatewise domination `z ≤ x + d`.
    intro k
    change (1 - t) * (x.val + d) k ≤ (x.val + d) k
    nlinarith [mul_nonneg ht0.le (hxd k)]
  · -- (iii) strict domination at `k₀` where `(x + d) k₀ > 0`.
    refine ⟨k₀, ?_⟩
    change (1 - t) * (x.val + d) k₀ < (x.val + d) k₀
    nlinarith [mul_pos ht0 hk₀]

/-- **Remark 3 — strong monotonicity + continuity + convexity make every improvement a
direction** (Lecture 4, printed p. 62, PDF p. 72). If `w` (`≿`) satisfies **strong
monotonicity** (`IsStronglyMonotone`, `L04-D2`), **continuity** (`IsContinuous`,
`L04-D4`), and **convexity** (`IsConvex3`, `L04-D7` — the upper-contour form the book's
proof uses; interchangeable with `IsConvex1`/`IsConvex2` via `L04-C2`), then any
improvement `d` at `x` (`w.IsImprovement x d`, `x + d ≻ x`) is an improvement direction:
`d ∈ improvementDirSet w x`. The **same** vector `d` plays both roles. The book's proof
(witness `λ* = 1`) picks, by continuity, a `z ≻ x` dominated coordinatewise by `x + d`,
then combines strong monotonicity, convexity, and transitivity on
`x + λd = λ(x + d) + (1 − λ)x`. See the section docstring and ledger `L04-C11` for the
encoding — in particular why "convexity" is rendered as `IsConvex3`. -/
theorem improvement_mem_improvementDirSet_of_stronglyMonotone_continuous_convex {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsStronglyMonotone) (hcont : w.IsContinuous) (hconv : w.IsConvex3)
    (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ) (hd : w.IsImprovement x d) :
    d ∈ improvementDirSet w x := by
  -- `hd` gives `x + d ≻ x`. Continuity + strong monotonicity produce (kernel
  -- `aux_exists_separating_point`) a `z ≻ x` coordinatewise below `x + d`, strict at
  -- `k₀`. Witness `λ* = 1`: for `0 < lam < 1`,
  --   `x + lam·d = lam·(x + d) + (1 − lam)·x ≥ lam·z + (1 − lam)·x = C` coordinatewise
  -- (strict at `k₀`), so strong monotonicity gives `x + lam·d ≻ C`; convexity gives
  -- `C ≿ x`; strict∘weak transitivity gives `x + lam·d ≻ x`.
  obtain ⟨hxd, hstrict⟩ := hd
  obtain ⟨z, hzx, hzle, k₀, hzlt⟩ :=
    aux_exists_separating_point w hmono hcont x d hxd hstrict
  refine ⟨1, one_pos, ?_⟩
  intro lam hlam0 hlam1
  have hcoord : ∀ k, (x.val + lam • d) k = lam * (x.val + d) k + (1 - lam) * x.val k := by
    intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hfeas : x.val + lam • d ∈ nonnegOrthant K := by
    intro k
    rw [hcoord k]
    exact add_nonneg (mul_nonneg hlam0.le (hxd k)) (mul_nonneg (by linarith) (x.property k))
  refine ⟨hfeas, ?_⟩
  set C := convexCombination lam hlam0.le hlam1.le z x with hC
  have hCcoord : ∀ k, C.val k = lam * z.val k + (1 - lam) * x.val k := by
    intro k; rw [hC]; simp only [convexCombination]
  -- (3d) `x + lam·d ≻ C` by strong monotonicity.
  have hdom : ∀ k, (⟨x.val + lam • d, hfeas⟩ : ↥(nonnegOrthant K)).val k ≥ C.val k := by
    intro k
    change (x.val + lam • d) k ≥ C.val k
    rw [hcoord k, hCcoord k]
    have := mul_le_mul_of_nonneg_left (hzle k) hlam0.le
    linarith
  have hne : (⟨x.val + lam • d, hfeas⟩ : ↥(nonnegOrthant K)) ≠ C := by
    intro h
    have hval : x.val + lam • d = C.val := Subtype.ext_iff.mp h
    have hk : (x.val + lam • d) k₀ = C.val k₀ := congrFun hval k₀
    rw [hcoord k₀, hCcoord k₀] at hk
    have := mul_lt_mul_of_pos_left hzlt hlam0
    linarith
  have h3d : w.Strict (⟨x.val + lam • d, hfeas⟩ : ↥(nonnegOrthant K)) C :=
    hmono ⟨x.val + lam • d, hfeas⟩ C hdom hne
  -- (3e) `C ≿ x` by convexity.
  have h3e : w.rel C x := by
    rw [hC]; exact hconv x z x lam hlam0 hlam1 hzx.1 (w.refl x)
  -- (3f) strict∘weak transitivity: `x + lam·d ≻ C ≿ x` gives `x + lam·d ≻ x`.
  exact ⟨w.trans _ C x h3d.1 h3e,
    fun hca => h3d.2 (w.trans C x ⟨x.val + lam • d, hfeas⟩ h3e hca)⟩

/-- **Remark 4 — monotonicity makes strictly-positive vectors directions** (Lecture 4,
printed p. 62, PDF p. 72). If `w` (`≿`) satisfies **plain monotonicity** (`IsMonotone`,
`L04-D1` — **not** strong monotonicity), then every `d` with all coordinates strictly
positive (`∀ k, 0 < d k`) is an improvement direction at `x`: `d ∈ improvementDirSet w
x`. There is **no** hypothesis that `d` is an improvement — for every `λ > 0` the shifted
bundle satisfies `(x + λd)ₖ = xₖ + λdₖ > xₖ` in every coordinate, so the strict clause of
monotonicity gives `x + λd ≻ x`. See the section docstring and ledger `L04-C11` for the
encoding — in particular that this uses *plain*, not strong, monotonicity. -/
theorem posDirection_mem_improvementDirSet_of_monotone {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (hmono : w.IsMonotone)
    (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ) (hd : ∀ k, 0 < d k) :
    d ∈ improvementDirSet w x := by
  -- Witness `λ* = 1`. For every `0 < lam < 1` the shifted bundle dominates `x`
  -- strictly in every coordinate (`(x + lam·d)ₖ = xₖ + lam·dₖ > xₖ`), so the strict
  -- clause of plain monotonicity gives `x + lam·d ≻ x`.
  refine ⟨1, one_pos, ?_⟩
  intro lam hlam0 hlam1
  have hcoord : ∀ k, (x.val + lam • d) k = x.val k + lam * d k := by
    intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hfeas : x.val + lam • d ∈ nonnegOrthant K := by
    intro k
    rw [hcoord k]
    have := mul_pos hlam0 (hd k)
    linarith [x.property k]
  refine ⟨hfeas, ?_⟩
  apply hmono.2
  intro k
  change (x.val + lam • d) k > x.val k
  rw [hcoord k]
  have := mul_pos hlam0 (hd k)
  linarith

/-!
## Differentiable preferences (Lecture 4, printed p. 62, PDF p. 72)

The book (printed p. 62, heading *Differentiable Preferences*):

> I view preferences as differentiable if they are consistent with the above procedure.
> The requirement of consistency is expressed by the following (nonconventional) formal
> definition of differentiable preferences where the preferences are confined to those
> that satisfy monotonicity and convexity.
> We say that the preference relation `≿` is **differentiable at `x`** if there is a
> function `v : X → ℝ^K₊`, such that `D_≿(x) = D_v(x)`. Preferences are **differentiable**
> if they are differentiable at any `x ∈ X`.

Two predicates on a preference `≿`: `IsDifferentiableAt w x` (pointwise) and
`IsDifferentiable w` (global). The pointwise predicate is the literal set equality
`D_≿(x) = D_v(x)` for **some** value function `v`, reusing the two sets already defined in
this file — `improvementDirSet w x` (`D_≿(x)`, `L04-D18`) and `valueEvalSet v x`
(`D_v(x)`, `L04-D17`). The global predicate quantifies the pointwise one over all bundles.

### The witness is the value function `v : X → ℝ^K₊`, quantified literally

The book writes the witness as a **function** `v : X → ℝ^K₊`, and we render it exactly so:
`∃ v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K), D_≿(x) = D_v(x)`, feeding `v` to the
existing `valueEvalSet` (whose first argument is precisely such a function `X → ℝ^K₊`).
Because `D_v(x) = valueEvalSet v x` depends only on the single value `v(x)`, this is
**equivalent** to the single-vector reading `∃ w ∈ ℝ^K₊, D_≿(x) = { d | d · w > 0 }` (from
a per-point vector, build the constant function; from a function, read its value at `x`) —
neither stronger nor weaker. We keep the literal function form because it is the book's
text verbatim and it reuses `valueEvalSet` directly rather than duplicating its
set-builder. For the global predicate the two readings coincide as well: the book imposes
**no** continuity/smoothness on `v` to separate "one function working at every `x`" from
"some value vector at each `x`".

### The confinement "monotonicity and convexity" is the ambient class, not the definiens

Rubinstein prefaces the formal definition with "*where the preferences are confined to
those that satisfy monotonicity and convexity*" — **plain** monotonicity + **plain**
convexity (**not** strong monotonicity, **not** strict convexity, **not** continuity).
The **formal** definition sentence he then states ("We say that `≿` is
differentiable at `x` if there is a function `v` … such that `D_≿(x) = D_v(x)`") contains
**no** monotonicity or convexity: the definiens is purely the set equality. The confinement
is a scoping remark on the class of preferences under discussion, not a conjunct of the
predicate. So we render the predicate as exactly the set equality and do **not** bake
monotonicity/convexity into it — a Definition has no conclusion to weaken, so a
confinement-free predicate is a faithful *generalization* that agrees with the book on the
confined class and extends harmlessly (the same discipline by which every sibling L04
definition omits ambient section assumptions). The monotonicity+convexity confinement lands
where it is actually consumed — the downstream Claim (a monotone, convex `≿`, derived there
from the utility's properties) — not on this Definition. (Design call surfaced for gate
(a); see ledger `L04-D19`.)

### Carrier and `K`

`K : ℕ` stays a free datum (no `K ≥ 1`), matching every sibling L04 item.
-/

/-- **Differentiable at a bundle** (Lecture 4, printed p. 62, PDF p. 72). The preference
`≿` (`w`) is **differentiable at `x`** iff there is a value function `v : X → ℝ^K₊` for
which the preference-driven improvement-direction set equals the value-vector evaluation
set: `D_≿(x) = D_v(x)`, i.e. `improvementDirSet w x = valueEvalSet v x`. The witness `v` is
quantified literally as the book's function `X → ℝ^K₊` (`↥(nonnegOrthant K) →
↥(nonnegOrthant K)`), fed to `valueEvalSet`; this is equivalent to quantifying a single
value vector `v(x) ∈ ℝ^K₊` (see the section docstring). The book's confinement to monotone +
convex preferences is the **ambient class** Rubinstein discusses, **not** part of this
formal definiens (which is exactly the set equality) — see the section docstring and ledger
`L04-D19`. `K` free. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsDifferentiableAt {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (x : ↥(nonnegOrthant K)) : Prop :=
  ∃ v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K), improvementDirSet w x = valueEvalSet v x

/-- **Differentiable preferences** (Lecture 4, printed p. 62, PDF p. 72). The preference
`≿` (`w`) is **differentiable** iff it is differentiable at every bundle `x ∈ X`:
`∀ x, w.IsDifferentiableAt x` — the book's global notion ("Preferences are differentiable
if they are differentiable at any `x ∈ X`"). As with the pointwise predicate, the book's
monotonicity+convexity confinement is the ambient class, **not** part of the definiens (see
the section docstring and ledger `L04-D19`). `K` free. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsDifferentiable {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) : Prop :=
  ∀ x : ↥(nonnegOrthant K), w.IsDifferentiableAt x

/-!
## Differentiable utility ⇒ differentiable preferences (Lecture 4, printed p. 63, PDF p. 73)

The book (printed p. 63, PDF p. 73, the Claim immediately following the definition of
differentiable preferences `L04-D19`):

> **Claim.** Any preference relation `≿`, which can be represented by a differentiable,
> strong monotonic and quasi-concave utility function `u`, is differentiable.

Rubinstein's proof takes the witness `v(x) = ∇u(x)` (the gradient), comparing `D_≿(x)`
with `D_v(x) = {d | d · ∇u(x) > 0}` over the **feasible** directions (`L04-D17`) — the
feasibility restriction correctly excludes, at a boundary `x`, an out-of-orthant direction
`d` with `d · ∇u(x) > 0` from *both* sides. But `v = ∇u` is nonetheless **refuted at a
boundary residue** (a bundle where `∇u` has both a positive and a zero partial): there a
*feasible in-orthant* improvement direction on which `∇u` evaluates to `0` sits in `D_≿(x)`
but not in `D_{∇u}(x)`, so `D_≿(x) ≠ D_{∇u}(x)` — a step of the printed proof that does not
carry over, which the feasibility restriction cannot mend. The formal Claim (`L04-D19`,
`L04-C12`) asks only for **some** `v`, so it is not thereby disproved (a repaired positive
witness realizes `D_≿(x)` at the residue); see the Claim's docstring and ledger `L04-C12`
for the concrete `u = w²` counterexample and the full account.

### The four hypotheses are all properties of the utility `u`, none of the preference `≿`

The Claim's four antecedents are properties of `u`, mapped as:

* **H1 — `u` represents `≿`.** `Represents w u` (`L02-D1`): `∀ x y, x ≿ y ↔ u x ≥ u y`.
* **H2 — `u` is differentiable.** `IsDifferentiableUtility u` (§ below).
* **H3 — `u` is strongly monotonic (strongly increasing).** `IsStronglyIncreasingOnOrthant u`
  (§ below).
* **H4 — `u` is quasi-concave.** `IsQuasiconcaveOnOrthant u` (`L04-C3`, `Convexity.lean`,
  the book's own upper-contour quasi-concavity).

**Continuity, convexity, and strong monotonicity of the *preference* `≿` are DERIVED,
not hypotheses.** The book's proof invokes "by continuity …", "by convexity and strong
monotonicity of `≿`", but the book states these *follow from* the utility hypotheses:
continuity of `≿` from `u` differentiable (⇒ continuous) + represented (H2, H1);
convexity of `≿` from `u` quasi-concave (H4, via `L04-C3`); strong monotonicity of `≿`
from `u` strongly increasing (H3). So **no** continuity/convexity/monotonicity premise on
`≿` appears among the hypotheses — adding one would be a silent strengthening (a DRIFT).
They are obligations discharged inside the proof from H1–H4, not free inputs.

### H2 — differentiable utility (`IsDifferentiableUtility`), the central modeling call

The book's differentiability of `u` (printed p. 63) is its non-standard *elementary*
notion: `u` has partials `∂u/∂xₖ`, `∇u(x)` is the vector of partials, and for **every**
direction `d`, `lim_{ε→0}[u(x+εd) − u(x)]/ε = d · ∇u(x)`.

* **The gradient field `∇u` is existentially bound.** `IsDifferentiableUtility u :=
  ∃ g, HasGradientField u g` — "u is differentiable" is a property of `u` alone, and
  `∇u` is determined by `u` (uniqueness of the directional derivative). The witness
  `v = ∇u` in the conclusion is this `g`, extracted in the proof.
* **`∇u(x)` is a RAW vector `Fin K → ℝ`, NOT an orthant element.** `g : X → (Fin K → ℝ)`.
  Nonnegativity of the gradient (`∇u(x) ∈ ℝ^K₊`, needed for `v = ∇u` to be a legal
  witness for `valueEvalSet`, whose value function is `X → ℝ^K₊`) is **derived from H3**
  (strong monotonicity ⇒ partials `≥ 0`) inside the proof — it is **not** assumed here.
  Typing `g` as `X → ↥(nonnegOrthant K)` would launder that derived fact into the
  hypothesis (a DRIFT); so `g` is raw, and the dot product is the explicit
  `∑ k, d k * g x k` (`linearValue`'s second argument must be a bundle, which the raw
  `g x` is not — so `linearValue` is not reused here; the explicit sum equals
  `linearValue d (v x)` once the proof packages `v x = ⟨g x, nonneg⟩`).
* **The directional derivative is an explicit ε-δ limit over FEASIBLE scalars.**
  `HasGradientField u g` says: for every `x`, direction `d`, and `η > 0`, there is a
  `δ > 0` such that for every `ε ≠ 0` with `|ε| < δ` **and** `x + εd ∈ X` (feasible), the
  difference quotient `(u(x+εd) − u x)/ε` is within `η` of `∑ k, d k · g(x)_k`. This is
  the book's limit written out. Restriction to **feasible `ε`** is (i) forced — `u` is
  defined only on `X`, so `u(x+εd)` is written only under the feasibility witness `h` —
  and (ii) the faithful resolution of the boundary subtlety: at interior `x` all small
  `ε` are feasible (two-sided derivative), at a boundary `x` only one side is (the
  one-sided derivative the book's "differentiability … is one-sided" gloss intends). The
  ε-δ form binds `h : feasible` as a hypothesis, so `u` is only applied where defined —
  transparent and totalization-free, unlike a Mathlib `HasDerivWithinAt` on a
  `dite`-totalized line function, and matching the file's explicit-ε convention
  (`IsNonsatiatedAt`, `IsContinuous`).
* **Why not Mathlib `fderiv`/`gradient`/`HasDerivWithinAt`.** `gradient`/`fderiv` need
  the *domain* to be a normed / inner-product space; the orthant `↥(nonnegOrthant K)` is
  a `Set`-subtype of `Fin K → ℝ`, not even a vector space (not closed under negative
  scaling), so reusing them would force retyping bundles through `EuclideanSpace`/`WithLp`
  — precisely the inner-product-space instance the lecture keeps off the carrier (the
  same reason `linearValue` and the explicit Euclidean distance exist).

### H3 — strongly increasing utility (`IsStronglyIncreasingOnOrthant`)

The Claim's "strong monotonic … utility function `u`" is read (extractor flag A) as `u`
**strongly increasing**: `(∀ k, xₖ ≥ yₖ) → x ≠ y → u x > u y` — the utility-side analogue
of strong monotonicity of a preference (`IsStronglyMonotone`, `L04-D2`), and equivalent
to it under `Represents` (H1). The Claim's hypothesis is stated on `u`, so it is rendered
on `u`.

### Witness quantification and no added structure

The conclusion is `w.IsDifferentiable` (`L04-D19`), `∀ x, ∃ v : X → ℝ^K₊, D_≿(x) = D_v(x)`
— the witness `v` a whole function (the proof supplies the single global `v = ∇u`,
matching `L04-D19`'s literal-function form). `K : ℕ` is a free datum (no `K ≥ 1`),
matching every sibling L04 item. See the ledger `L04-C12` for the per-hypothesis
faithfulness table.
-/

/-- (Internal statement-vocabulary for the Claim `L04-C12`, not itself a book Definition
— like `IsQuasiconcaveOnOrthant`; unregistered per CLAUDE.md §2.8.) `g` is the
**gradient field `∇u`** of a utility `u` on `ℝ^K₊`. For every bundle `x` and every
direction `d : ℝ^K`, the directional derivative of `u` at `x` along `d` equals
`d · g(x) = ∑ₖ dₖ · g(x)ₖ`, written as the explicit ε-δ limit of the difference quotient
`(u(x+εd) − u(x))/ε` — taken over **feasible** scalars `ε` (those with `x + εd ∈ X`), so
that `u` is applied only where it is defined and the derivative is one-sided at the
orthant boundary (the book's p. 63 differentiability, elementary reading). The gradient
`g x` is a **raw** vector `Fin K → ℝ` — nonnegativity of `∇u` is *not* assumed here (it is
derived from strong monotonicity where the Claim needs it), so the dot product is the
explicit `∑ k, d k * g x k`, not `linearValue` (whose second argument would have to be a
nonnegative bundle). See the section docstring and ledger `L04-C12`. -/
def HasGradientField {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ)
    (g : ↥(nonnegOrthant K) → (Fin K → ℝ)) : Prop :=
  ∀ (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ) (η : ℝ), 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
      ∀ (h : x.val + ε • d ∈ nonnegOrthant K),
        |(u ⟨x.val + ε • d, h⟩ - u x) / ε - ∑ k, d k * g x k| < η

/-- (Internal statement-vocabulary for the Claim `L04-C12`, not itself a book Definition;
unregistered per CLAUDE.md §2.8.) A utility `u : ℝ^K₊ → ℝ` is **differentiable** iff it
has a gradient field `∇u`: `∃ g, HasGradientField u g`. This is the book's elementary
differentiability of `u` (printed p. 63) — the gradient `∇u`, a property of `u` alone
(existentially bound, since `∇u` is determined by `u`), together with the
directional-derivative formula for every direction. See `HasGradientField`, the section
docstring, and ledger `L04-C12`. -/
def IsDifferentiableUtility {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ) : Prop :=
  ∃ g : ↥(nonnegOrthant K) → (Fin K → ℝ), HasGradientField u g

/-- (Internal statement-vocabulary for the Claim `L04-C12`, not itself a book Definition
— like `IsQuasiconcaveOnOrthant`; unregistered per CLAUDE.md §2.8.) A utility
`u : ℝ^K₊ → ℝ` is **strongly increasing** iff, for all bundles `x, y`, weak coordinatewise
dominance together with distinctness implies strictly greater utility:
`(∀ k, xₖ ≥ yₖ) → x ≠ y → u x > u y`. This is the utility-side analogue of strong
monotonicity of a preference (`IsStronglyMonotone`, `L04-D2`); under a representation
`Represents w u` it is equivalent to `w.IsStronglyMonotone`. The reading of the Claim's
"strong monotonic … utility function" (extractor flag A). See the section docstring and
ledger `L04-C12`. -/
def IsStronglyIncreasingOnOrthant {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ) : Prop :=
  ∀ x y : ↥(nonnegOrthant K), (∀ k, x.val k ≥ y.val k) → x ≠ y → u x > u y

/-- (Internal helper, not a book item.) Under a representation `Represents w u`, strict
preference `x ≻ y` (`w.Strict`) is exactly the strict utility inequality `u x > u y`. -/
theorem aux_strict_iff_gt {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ)
    (hrep : Represents w u) (a b : ↥(nonnegOrthant K)) :
    w.Strict a b ↔ u a > u b := by
  unfold WeakPreference.Strict
  rw [hrep a b, hrep b a]
  constructor
  · rintro ⟨_, h2⟩; exact not_le.mp h2
  · intro h; exact ⟨h.le, not_le.mpr h⟩

/-- (Internal helper, not a book item.) The dot product of the axis direction `eₖ`
(`= update 0 k 1`) with any vector `v` picks out the `k`-th coordinate: `∑ⱼ (eₖ)ⱼ vⱼ = v k`. -/
theorem aux_axis_dot {K : ℕ} (v : Fin K → ℝ) (k : Fin K) :
    ∑ j, (Function.update (0 : Fin K → ℝ) k 1) j * v j = v k := by
  rw [Fintype.sum_eq_single k]
  · rw [Function.update_self]; ring
  · intro j hj; rw [Function.update_of_ne hj]; simp

/-- (Internal helper, not a book item.) Strong monotonicity forces every partial
derivative to be nonnegative: `0 ≤ ∂u/∂xₖ = g x k`. Moving along the axis direction `eₖ`
with `ε > 0` keeps the difference quotient strictly positive (strong increase), and the
gradient field pins its `ε → 0⁺` limit to `g x k`; a nonnegative limit of positive
quotients gives `0 ≤ g x k`. -/
theorem aux_gradient_nonneg {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ)
    (g : ↥(nonnegOrthant K) → (Fin K → ℝ)) (hg : HasGradientField u g)
    (hmono : IsStronglyIncreasingOnOrthant u) (x : ↥(nonnegOrthant K)) (k : Fin K) :
    0 ≤ g x k := by
  by_contra hcon
  have hgk : g x k < 0 := not_le.mp hcon
  -- The axis direction `eₖ = update 0 k 1`; its dot product with `g x` is `g x k`.
  have hsum : ∑ j, (Function.update (0 : Fin K → ℝ) k 1) j * g x j = g x k := by
    rw [Fintype.sum_eq_single k]
    · rw [Function.update_self]; ring
    · intro j hj; rw [Function.update_of_ne hj]; simp
  obtain ⟨δ, hδ, hδp⟩ :=
    hg x (Function.update (0 : Fin K → ℝ) k 1) (-g x k / 2) (by linarith)
  -- Feasibility of `x + (δ/2)·eₖ` (raising coordinate `k`, others unchanged).
  have hmem : x.val + (δ/2) • (Function.update (0 : Fin K → ℝ) k 1) ∈ nonnegOrthant K := by
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; rw [Function.update_self, mul_one]; linarith [x.property j]
    · rw [Function.update_of_ne hjk, Pi.zero_apply, mul_zero, add_zero]; exact x.property j
  -- The difference quotient is strictly positive by strong increase.
  have hquot_pos :
      0 < (u ⟨x.val + (δ/2) • (Function.update (0 : Fin K → ℝ) k 1), hmem⟩ - u x) / (δ/2) := by
    apply div_pos _ (by linarith)
    have hdom : ∀ j,
        (⟨x.val + (δ/2) • (Function.update (0 : Fin K → ℝ) k 1), hmem⟩ :
          ↥(nonnegOrthant K)).val j ≥ x.val j := by
      intro j
      change (x.val + (δ/2) • (Function.update (0 : Fin K → ℝ) k 1)) j ≥ x.val j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hjk : j = k
      · subst hjk; rw [Function.update_self, mul_one]; linarith
      · rw [Function.update_of_ne hjk, Pi.zero_apply, mul_zero, add_zero]
    have hne : (⟨x.val + (δ/2) • (Function.update (0 : Fin K → ℝ) k 1), hmem⟩ :
        ↥(nonnegOrthant K)) ≠ x := by
      intro h
      have hval := congrFun (Subtype.ext_iff.mp h) k
      change (x.val + (δ/2) • (Function.update (0 : Fin K → ℝ) k 1)) k = x.val k at hval
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, mul_one] at hval
      linarith
    have := hmono ⟨x.val + (δ/2) • (Function.update (0 : Fin K → ℝ) k 1), hmem⟩ x hdom hne
    linarith
  have hbound := hδp (δ/2) (by intro h; linarith) (by rw [abs_of_pos (by linarith)]; linarith) hmem
  rw [hsum, abs_lt] at hbound
  linarith [hbound.2, hquot_pos]

/-- (Internal helper, not a book item.) The weak first-order condition of quasi-concavity:
if `u y ≥ u x` then `∑ₖ (yₖ − xₖ)·g x k ≥ 0`. For `t ∈ (0,1)` the convex combination
`x + t(y − x)` has `u ≥ u x` (quasi-concavity, both `y` and `x` in the `u x` upper
contour), so the difference quotient along `y − x` is `≥ 0`; the gradient field pins its
`t → 0⁺` limit to `∑ₖ (yₖ − xₖ)·g x k`, a nonnegative limit of nonnegative quotients. -/
theorem aux_qc_firstorder_weak {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ)
    (g : ↥(nonnegOrthant K) → (Fin K → ℝ)) (hg : HasGradientField u g)
    (hqc : IsQuasiconcaveOnOrthant u) (x y : ↥(nonnegOrthant K)) (hxy : u y ≥ u x) :
    0 ≤ ∑ k, (y.val k - x.val k) * g x k := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨δ, hδ, hδp⟩ :=
    hg x (fun i => y.val i - x.val i) (-(∑ k, (y.val k - x.val k) * g x k) / 2) (by linarith)
  set t := min (δ/2) (1/2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htδ : |t| < δ := by
    rw [abs_of_pos ht0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmem : x.val + t • (fun i => y.val i - x.val i) ∈ nonnegOrthant K := by
    intro k
    have hval : (x.val + t • (fun i => y.val i - x.val i)) k = t * y.val k + (1 - t) * x.val k := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hval]
    exact add_nonneg (mul_nonneg ht0.le (y.property k)) (mul_nonneg (by linarith) (x.property k))
  have hcc : (⟨x.val + t • (fun i => y.val i - x.val i), hmem⟩ : ↥(nonnegOrthant K))
      = convexCombination t ht0.le ht1.le y x := by
    apply Subtype.ext; funext k
    simp only [convexCombination, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hvalge : u ⟨x.val + t • (fun i => y.val i - x.val i), hmem⟩ ≥ u x := by
    rw [hcc]; exact hqc x y x t ht0 ht1 hxy (le_refl _)
  have hquot : 0 ≤ (u ⟨x.val + t • (fun i => y.val i - x.val i), hmem⟩ - u x) / t :=
    div_nonneg (by linarith) ht0.le
  have hbound := hδp t (by intro h; linarith) htδ hmem
  have hbound2 : (u ⟨x.val + t • (fun i => y.val i - x.val i), hmem⟩ - u x) / t
      - (∑ k, (y.val k - x.val k) * g x k) < -(∑ k, (y.val k - x.val k) * g x k) / 2 :=
    (abs_lt.mp hbound).2
  linarith [hbound2, hquot]

/-- (Internal helper, not a book item.) The `⊇` inclusion `D_v(x) ⊆ D_≿(x)`: a feasible
direction `d` with strictly positive value-weighted gradient change `∑ₖ dₖ·g x k > 0` is
an improvement direction. Take `η = c/2` with `c = ∑ₖ dₖ·g x k`; the gradient field makes
the difference quotient exceed `c/2 > 0` on a threshold `min δ λ*` (feasibility from
`IsFeasibleDirection`), so `u(x+λd) > u x`, i.e. `x + λd ≻ x` (`Represents`), for every
`λ` below the threshold. -/
theorem aux_mem_improvementDirSet_of_feasible_pos_dotGradient {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ)
    (g : ↥(nonnegOrthant K) → (Fin K → ℝ)) (hg : HasGradientField u g)
    (hrep : Represents w u) (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ)
    (hfeas : IsFeasibleDirection x d) (hpos : 0 < ∑ k, d k * g x k) :
    d ∈ improvementDirSet w x := by
  obtain ⟨lamStar, hlamStar, hlamfeas⟩ := hfeas
  obtain ⟨δ, hδ, hδp⟩ := hg x d ((∑ k, d k * g x k) / 2) (by linarith)
  refine ⟨min δ lamStar, lt_min hδ hlamStar, ?_⟩
  intro lam hlam0 hlamlt
  have hlamδ : lam < δ := lt_of_lt_of_le hlamlt (min_le_left _ _)
  have hlamls : lam < lamStar := lt_of_lt_of_le hlamlt (min_le_right _ _)
  have hmem : x.val + lam • d ∈ nonnegOrthant K := hlamfeas lam hlam0 hlamls
  refine ⟨hmem, ?_⟩
  have hbound2 : -((∑ k, d k * g x k) / 2) <
      (u ⟨x.val + lam • d, hmem⟩ - u x) / lam - (∑ k, d k * g x k) :=
    (abs_lt.mp (hδp lam (by intro h; linarith)
      (by rw [abs_of_pos hlam0]; exact hlamδ) hmem)).1
  have hquotpos : 0 < (u ⟨x.val + lam • d, hmem⟩ - u x) / lam := by linarith [hbound2, hpos]
  have hnum : 0 < u ⟨x.val + lam • d, hmem⟩ - u x := by
    rcases div_pos_iff.mp hquotpos with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  rw [aux_strict_iff_gt w u hrep]
  linarith [hnum]

/-- (Internal helper, not a book item.) The feasibility half of `D_≿(x) ⊆ D_v(x)`: an
improvement direction is a feasible direction (its own threshold `λ*` witnesses
feasibility, since each `IsImprovement` folds in `x + λd ∈ X`). -/
theorem aux_isFeasibleDirection_of_mem_improvementDirSet {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ)
    (hd : d ∈ improvementDirSet w x) : IsFeasibleDirection x d := by
  obtain ⟨lamStar, hlamStar, hforall⟩ := hd
  refine ⟨lamStar, hlamStar, ?_⟩
  intro lam hlam0 hlamlt
  obtain ⟨hmem, _⟩ := hforall lam hlam0 hlamlt
  exact hmem

/-- (Internal helper, not a book item.) The strict positivity `∑ₖ dₖ·g x k > 0` for an
improvement direction `d`, in the sub-case where the **value-weighted stock**
`∑ₖ xₖ·g x k > 0` (which includes every interior bundle). The weak bound `≥ 0` is
quasi-concavity's first-order condition (`aux_qc_firstorder_weak`); strictness rules out
`= 0` by a **single-coordinate perturbation**: at the improvement point `p = x + (λ*/2)d`,
positive stock forces a coordinate `k₁` with `pₖ₁ > 0` and `g x k₁ > 0`; lowering that
coordinate, `d' = (λ*/2)d − s·e_{k₁}`, gives (by directional continuity of `u` at `p`) a
still-improving feasible direction whose gradient change `∑ₖ d'ₖ·g x k = −s·g x k₁` is
strictly negative, contradicting the weak first-order bound. -/
theorem aux_pos_dotGradient_of_stock_pos {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ)
    (g : ↥(nonnegOrthant K) → (Fin K → ℝ)) (hg : HasGradientField u g)
    (hrep : Represents w u) (hqc : IsQuasiconcaveOnOrthant u)
    (hmono : IsStronglyIncreasingOnOrthant u) (x : ↥(nonnegOrthant K)) (d : Fin K → ℝ)
    (hd : d ∈ improvementDirSet w x) (hstock : 0 < ∑ k, x.val k * g x k) :
    0 < ∑ k, d k * g x k := by
  -- The improvement point `p = x + (λ*/2)·d ≻ x`.
  obtain ⟨lamStar, hlamStar, hforall⟩ := hd
  have hhalf0 : (0 : ℝ) < lamStar / 2 := by linarith
  have hhalflt : lamStar / 2 < lamStar := by linarith
  obtain ⟨hp, hstrict⟩ := hforall (lamStar / 2) hhalf0 hhalflt
  set p : ↥(nonnegOrthant K) := ⟨x.val + (lamStar / 2) • d, hp⟩ with hpdef
  have hpval : ∀ k, p.val k = x.val k + (lamStar / 2) * d k := by
    intro k; rw [hpdef]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hup : u x < u p := (aux_strict_iff_gt w u hrep p x).mp hstrict
  -- Weak first-order bound at `p`, split as `(λ*/2)·∑ dₖ gₖ ≥ 0`.
  have hweaksum : 0 ≤ ∑ k, (p.val k - x.val k) * g x k :=
    aux_qc_firstorder_weak u g hg hqc x p hup.le
  have hsplit : ∑ k, (p.val k - x.val k) * g x k = (lamStar / 2) * ∑ k, d k * g x k := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [hpval k]; ring
  have hweak : 0 ≤ ∑ k, d k * g x k := by
    by_contra hS
    have hneg : (lamStar / 2) * ∑ k, d k * g x k < 0 := mul_neg_of_pos_of_neg hhalf0 (not_le.mp hS)
    rw [← hsplit] at hneg; linarith [hweaksum]
  by_contra hcon
  have hzeroSum : ∑ k, d k * g x k = 0 := le_antisymm (not_lt.mp hcon) hweak
  -- `p·g = stock > 0`, so some coordinate `k₁` has `pₖ₁ > 0` and `g x k₁ > 0`.
  have hpg : ∑ k, p.val k * g x k = ∑ k, x.val k * g x k + (lamStar / 2) * ∑ k, d k * g x k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; rw [hpval k]; ring
  have hpgpos : 0 < ∑ k, p.val k * g x k := by rw [hpg, hzeroSum, mul_zero, add_zero]; exact hstock
  have hnonneg_term : ∀ k ∈ Finset.univ, 0 ≤ p.val k * g x k := fun k _ =>
    mul_nonneg (p.property k) (aux_gradient_nonneg u g hg hmono x k)
  obtain ⟨k₁, -, hk₁⟩ := (Finset.sum_pos_iff_of_nonneg hnonneg_term).mp hpgpos
  have hpk1 : 0 < p.val k₁ := by
    rcases mul_pos_iff.mp hk₁ with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · exact absurd h (not_lt.mpr (aux_gradient_nonneg u g hg hmono x k₁))
  have hgk1 : 0 < g x k₁ := by
    rcases mul_pos_iff.mp hk₁ with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (not_lt.mpr (p.property k₁))
  -- Directional continuity of `u` at `p` along `-e_{k₁}`.
  obtain ⟨δ', hδ', hδ'p⟩ := hg p (-(Function.update (0 : Fin K → ℝ) k₁ 1)) 1 (by norm_num)
  set A := ∑ k, (-(Function.update (0 : Fin K → ℝ) k₁ 1)) k * g p k with hAdef
  set m := u p - u x with hmdef
  have hm0 : 0 < m := by rw [hmdef]; linarith
  set s := min (δ' / 2) (min (p.val k₁) (m / (2 * (|A| + 1)))) with hsdef
  have hs0 : 0 < s := lt_min (by linarith) (lt_min hpk1 (by positivity))
  have hs_δ' : s < δ' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs_pk1 : s ≤ p.val k₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hs_m : s ≤ m / (2 * (|A| + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  -- The perturbed point `q = p + s·(-e_{k₁}) = x + d'` stays feasible (only lowers `k₁`).
  have hq : p.val + s • (-(Function.update (0 : Fin K → ℝ) k₁ 1)) ∈ nonnegOrthant K := by
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg]
    by_cases hjk : j = k₁
    · subst hjk; rw [Function.update_self, mul_one]; linarith [hs_pk1]
    · rw [Function.update_of_ne hjk, Pi.zero_apply, mul_zero, neg_zero, add_zero]; exact p.property j
  set q : ↥(nonnegOrthant K) := ⟨p.val + s • (-(Function.update (0 : Fin K → ℝ) k₁ 1)), hq⟩
    with hqdef
  have hqb := hδ'p s (ne_of_gt hs0) (by rw [abs_of_pos hs0]; exact hs_δ') hq
  rw [← hqdef] at hqb
  -- Improvement `u q > u x`, from the difference-quotient lower bound.
  have hlow : A - 1 < (u q - u p) / s := by linarith [(abs_lt.mp hqb).1]
  have hlow2 : (A - 1) * s < u q - u p := (lt_div_iff₀ hs0).mp hlow
  have hbnd : -m ≤ (A - 1) * s := by
    have hA1 : -(|A| + 1) ≤ A - 1 := by linarith [neg_abs_le A]
    have h2 : (-(|A| + 1)) * s ≤ (A - 1) * s := mul_le_mul_of_nonneg_right hA1 hs0.le
    have h3 : s * (2 * (|A| + 1)) ≤ m := (le_div_iff₀ (by positivity)).mp hs_m
    have h4 : (|A| + 1) * s ≤ m / 2 := by nlinarith [h3]
    have h5 : (-(|A| + 1)) * s = -((|A| + 1) * s) := by ring
    linarith [h2, h4, h5, hm0]
  have huq : u x < u q := by
    have hb := hbnd; rw [hmdef] at hb; linarith [hlow2, hb]
  -- Weak first-order bound at `q`, computed as `∑ₖ (qₖ − xₖ) gₖ = −s·g x k₁ < 0`.
  have hqweak : 0 ≤ ∑ k, (q.val k - x.val k) * g x k :=
    aux_qc_firstorder_weak u g hg hqc x q huq.le
  have hqval : ∀ k, q.val k - x.val k
      = (lamStar / 2) * d k - s * (Function.update (0 : Fin K → ℝ) k₁ 1) k := by
    intro k
    have e : q.val k = p.val k - s * (Function.update (0 : Fin K → ℝ) k₁ 1) k := by
      rw [hqdef]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg, sub_eq_add_neg]
    rw [e, hpval k]; ring
  have hqsum : ∑ k, (q.val k - x.val k) * g x k = -(s * g x k₁) := by
    have step : ∑ k, (q.val k - x.val k) * g x k
        = (lamStar / 2) * (∑ k, d k * g x k)
          - s * (∑ k, (Function.update (0 : Fin K → ℝ) k₁ 1) k * g x k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; rw [hqval k]; ring
    rw [step, hzeroSum, aux_axis_dot]; ring
  rw [hqsum] at hqweak
  nlinarith [hqweak, mul_pos hs0 hgk1]

/-- (Internal helper, not a book item.) **Node 1 — differentiability at the origin.**
At the origin bundle `x = 0` (`∀ k, x.val k = 0`), the witness value function is the
constant **all-ones** vector `v ≡ 𝟙 = ⟨fun _ => 1, _⟩`: there `D_≿(0) = D_𝟙(0) =
{d feasible | ∑ₖ dₖ > 0}`. Feasibility at the origin is exactly coordinatewise
nonnegativity (`0 + λd ∈ ℝ^K₊` for small `λ > 0` iff every `dₖ ≥ 0`), and for such a `d`,
`∑ₖ dₖ > 0 ⟺ d ≠ 0`. Uses only strong increase (H3), feasibility, and the representation
(H1) — no gradient field, no quasi-concavity. -/
theorem aux_isDifferentiableAt_origin {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ)
    (hrep : Represents w u) (hmono : IsStronglyIncreasingOnOrthant u)
    (x : ↥(nonnegOrthant K)) (hx0 : ∀ k, x.val k = 0) :
    w.IsDifferentiableAt x := by
  -- Witness: the constant all-ones value function.
  refine ⟨fun _ => ⟨fun _ => 1, fun _ => zero_le_one⟩, ?_⟩
  -- The all-ones value evaluates a direction to the sum of its coordinates.
  have hlin : ∀ d : Fin K → ℝ,
      linearValue d (⟨fun _ => 1, fun _ => zero_le_one⟩ : ↥(nonnegOrthant K)) = ∑ k, d k := by
    intro d
    unfold linearValue
    apply Finset.sum_congr rfl
    intro k _
    change d k * (1 : ℝ) = d k
    ring
  -- At the origin, feasibility of `d` is exactly coordinatewise nonnegativity `d ≥ 0`.
  have hfeas_iff : ∀ d : Fin K → ℝ, IsFeasibleDirection x d ↔ ∀ k, 0 ≤ d k := by
    intro d
    constructor
    · rintro ⟨lamStar, hlamStar, hforall⟩ k
      have hmem := hforall (lamStar / 2) (by linarith) (by linarith) k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0 k, zero_add] at hmem
      by_contra hneg
      rw [not_le] at hneg
      linarith [mul_neg_of_pos_of_neg (show (0 : ℝ) < lamStar / 2 by linarith) hneg]
    · intro hd
      refine ⟨1, one_pos, ?_⟩
      intro lam hlam0 _ k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0 k, zero_add]
      exact mul_nonneg hlam0.le (hd k)
  ext d
  simp only [valueEvalSet, Set.mem_setOf_eq, hlin]
  constructor
  · -- `d ∈ D_≿(0)` ⟹ feasible ∧ `∑ₖ dₖ > 0`.
    intro hd
    have hfeas : IsFeasibleDirection x d :=
      aux_isFeasibleDirection_of_mem_improvementDirSet w x d hd
    refine ⟨hfeas, ?_⟩
    have hdnn : ∀ k, 0 ≤ d k := (hfeas_iff d).mp hfeas
    -- `d ≠ 0`: else the improvement `λ • d = 0` would give `x ≻ x`.
    obtain ⟨lamStar, hlamStar, hforall⟩ := hd
    obtain ⟨hp, hstrict⟩ := hforall (lamStar / 2) (by linarith) (by linarith)
    have hex : ∃ k, 0 < d k := by
      by_contra hcon
      have hcon' : ∀ k, d k ≤ 0 := fun k => not_lt.mp (fun h => hcon ⟨k, h⟩)
      have hd0 : ∀ k, d k = 0 := fun k => le_antisymm (hcon' k) (hdnn k)
      apply WeakPreference.Strict.irrefl w x
      have hpteq : (⟨x.val + (lamStar / 2) • d, hp⟩ : ↥(nonnegOrthant K)) = x := by
        apply Subtype.ext
        change x.val + (lamStar / 2) • d = x.val
        funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd0 k, mul_zero, add_zero]
      rwa [hpteq] at hstrict
    obtain ⟨k₀, hk₀⟩ := hex
    exact Finset.sum_pos' (fun k _ => hdnn k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩
  · -- feasible ∧ `∑ₖ dₖ > 0` ⟹ `d ∈ D_≿(0)`.
    rintro ⟨hfeas, hpos⟩
    have hdnn : ∀ k, 0 ≤ d k := (hfeas_iff d).mp hfeas
    have hex : ∃ k, 0 < d k := by
      by_contra hcon
      have hcon' : ∀ k, d k ≤ 0 := fun k => not_lt.mp (fun h => hcon ⟨k, h⟩)
      have hd0 : ∀ k, d k = 0 := fun k => le_antisymm (hcon' k) (hdnn k)
      have hz : (∑ k, d k) = 0 := Finset.sum_eq_zero (fun k _ => hd0 k)
      linarith
    obtain ⟨k₀, hk₀⟩ := hex
    refine ⟨1, one_pos, ?_⟩
    intro lam hlam0 _
    have hmem : x.val + lam • d ∈ nonnegOrthant K := by
      intro k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0 k, zero_add]
      exact mul_nonneg hlam0.le (hdnn k)
    refine ⟨hmem, ?_⟩
    rw [aux_strict_iff_gt w u hrep]
    refine hmono ⟨x.val + lam • d, hmem⟩ x ?_ ?_
    · intro k
      change (x.val + lam • d) k ≥ x.val k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0 k]
      have := mul_nonneg hlam0.le (hdnn k)
      linarith
    · intro heq
      have hval := congrFun (Subtype.ext_iff.mp heq) k₀
      change (x.val + lam • d) k₀ = x.val k₀ at hval
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0 k₀] at hval
      have := mul_pos hlam0 hk₀
      linarith

/-- (Internal helper, not a book item.) **Node 2 — differentiability at a positive-stock
bundle.** When the **value-weighted stock** `∑ₖ xₖ·g x k > 0` (which includes every
interior bundle), the witness value function is the gradient `v z = ∇u(z) = ⟨g z, ·⟩` (its
nonnegativity from `aux_gradient_nonneg`), and `D_≿(x) = D_v(x)`. The `⊆` inclusion is the
feasibility half (`aux_isFeasibleDirection_of_mem_improvementDirSet`) and the strict
positivity `∑ₖ dₖ·g x k > 0` (`aux_pos_dotGradient_of_stock_pos`, the load-bearing survivor
that uses only the primitive first-order lemmas); the `⊇` inclusion is
`aux_mem_improvementDirSet_of_feasible_pos_dotGradient`. -/
theorem aux_isDifferentiableAt_of_stock_pos {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ)
    (g : ↥(nonnegOrthant K) → (Fin K → ℝ)) (hg : HasGradientField u g)
    (hrep : Represents w u) (hmono : IsStronglyIncreasingOnOrthant u)
    (hqc : IsQuasiconcaveOnOrthant u) (x : ↥(nonnegOrthant K))
    (hstock : 0 < ∑ k, x.val k * g x k) :
    w.IsDifferentiableAt x := by
  refine ⟨fun z => ⟨g z, fun k => aux_gradient_nonneg u g hg hmono z k⟩, ?_⟩
  ext d
  simp only [valueEvalSet, Set.mem_setOf_eq, linearValue]
  constructor
  · intro hd
    refine ⟨aux_isFeasibleDirection_of_mem_improvementDirSet w x d hd, ?_⟩
    exact aux_pos_dotGradient_of_stock_pos w u g hg hrep hqc hmono x d hd hstock
  · rintro ⟨hfeas, hpos⟩
    exact aux_mem_improvementDirSet_of_feasible_pos_dotGradient w u g hg hrep x d hfeas hpos

/-- (Internal helper, not a book item.) **Residue structure — the gradient vanishes on the
support of `x`.** At a **residue** bundle `x` (value-weighted stock `∑ₖ xₖ · g x k = 0`),
every summand `xₖ · g x k` is nonnegative (`x.property k` and `aux_gradient_nonneg`), so a
zero sum forces each summand to vanish: `x.val k * g x k = 0` for every `k` — equivalently
`g x k = 0` wherever `x.val k > 0`. This is the load-bearing structural fact of a residue;
it localizes the residual differentiability gap `aux_residue_nonorigin_witness` to the
boundary-active coordinates (`x.val k = 0`). -/
theorem aux_residue_term_zero {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ)
    (g : ↥(nonnegOrthant K) → (Fin K → ℝ)) (hg : HasGradientField u g)
    (hmono : IsStronglyIncreasingOnOrthant u) (x : ↥(nonnegOrthant K))
    (hstock0 : ∑ k, x.val k * g x k = 0) (k : Fin K) :
    x.val k * g x k = 0 := by
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ x.val j * g x j := fun j _ =>
    mul_nonneg (x.property j) (aux_gradient_nonneg u g hg hmono x j)
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hstock0 k (Finset.mem_univ k)

/-- (Internal helper, not a book item.) **Residue first-order sign — the weak (`⊆`) half of
the residue analysis.** At a residue bundle `x`, every **feasible** direction `d` has
nonnegative value-weighted gradient change `∑ₖ dₖ · g x k ≥ 0`. On a support coordinate
(`x.val k > 0`) the gradient vanishes (`aux_residue_term_zero`), so its summand is `0`; on a
boundary-active coordinate (`x.val k = 0`) feasibility forces `dₖ ≥ 0` and `g x k ≥ 0`, so
its summand is nonnegative. With `aux_isFeasibleDirection_of_mem_improvementDirSet` this
yields `D_≿(x) ⊆ {d feasible | ∑ₖ dₖ g x k ≥ 0}`. The **strict** sharpening — pinning a
single value vector `v` with `D_≿(x) = {d feasible | d·v > 0}` — is the residual gap
`aux_residue_nonorigin_witness` (it needs second-order information the weak bound cannot
supply, since the improvement structure of the `L = 0` face is not first-order). -/
theorem aux_residue_dotGradient_nonneg_of_feasible {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ)
    (g : ↥(nonnegOrthant K) → (Fin K → ℝ)) (hg : HasGradientField u g)
    (hmono : IsStronglyIncreasingOnOrthant u) (x : ↥(nonnegOrthant K))
    (hstock0 : ∑ k, x.val k * g x k = 0) (d : Fin K → ℝ)
    (hfeas : IsFeasibleDirection x d) :
    0 ≤ ∑ k, d k * g x k := by
  obtain ⟨lamStar, hlamStar, hforall⟩ := hfeas
  apply Finset.sum_nonneg
  intro k _
  by_cases hxk : x.val k = 0
  · -- Boundary-active coordinate: feasibility ⟹ `dₖ ≥ 0`, and `g x k ≥ 0`.
    have hmem := hforall (lamStar / 2) (by linarith) (by linarith) k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxk, zero_add] at hmem
    have hdk : 0 ≤ d k := by
      by_contra hneg
      rw [not_le] at hneg
      linarith [mul_neg_of_pos_of_neg (show (0 : ℝ) < lamStar / 2 by linarith) hneg]
    exact mul_nonneg hdk (aux_gradient_nonneg u g hg hmono x k)
  · -- Support coordinate: `g x k = 0`, so the summand vanishes.
    have hgk : g x k = 0 := by
      rcases mul_eq_zero.mp (aux_residue_term_zero u g hg hmono x hstock0 k) with h | h
      · exact absurd h hxk
      · exact h
    rw [hgk, mul_zero]

def aux_residue_nonorigin_witness_asProp : Prop :=
  ∀ {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ)
    (g : ↥(nonnegOrthant K) → (Fin K → ℝ)) (_hg : HasGradientField u g)
    (_hrep : Represents w u) (_hmono : IsStronglyIncreasingOnOrthant u)
    (_hqc : IsQuasiconcaveOnOrthant u) (x : ↥(nonnegOrthant K))
    (_hstock0 : ∑ k, x.val k * g x k = 0) (_hxne : ¬ ∀ k, x.val k = 0),
    ∃ v : ↥(nonnegOrthant K), improvementDirSet w x = valueEvalSet (fun _ => v) x

def isDifferentiable_of_represents_differentiable_stronglyIncreasing_quasiconcave_asProp : Prop :=
  ∀ {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K)) (u : ↥(nonnegOrthant K) → ℝ)
    (_hrep : Represents w u)
    (_hdiff : IsDifferentiableUtility u)
    (_hmono : IsStronglyIncreasingOnOrthant u)
    (_hqc : IsQuasiconcaveOnOrthant u),
    w.IsDifferentiable

end Rubinstein.Lecture04
