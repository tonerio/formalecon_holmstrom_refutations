# FormalEcon: five refuted statements and their repairs

**Result: all five open ledger statements at the pinned revision are false as formalized.**
In particular, both information equivalences fail in the **valuable ⇒ informative**
direction. The counterexample has a binary, action-independent conditional randomizer,
a risk-neutral principal and a strictly risk-averse agent. The certainty equivalent
preserves the agent's objective at **every** action, including its maximizing action.
What fails is integrability for the principal at that action.

This is a local mathematical result about [FormalEconomics](https://github.com/formal-economics/formal-economics/tree/0747db1a64949b3b1d744fa76eb46898fca7d518)
at `0747db1a64949b3b1d744fa76eb46898fca7d518`. It does not change that ledger
or purport to settle other interpretations of the printed texts. The snapshot has
one `PARTIAL` row and four `STATED` rows, **not** five missing positive proofs.
The other records below are identified separately.

## 1. Exact targets

In the upstream column, `L4` denotes `Rubinstein.Lecture04`, `S` denotes
`Papers.Holmstrom1979.SignalModel`, and `GS` denotes
`Papers.Holmstrom1979.GeneralSignalModel`. All line numbers refer to the pinned
upstream checkout. [Kernel comparisons](audit/negations.tsv) give the unabbreviated names.
For polymorphic targets the check instantiates universes at zero: a counterexample
there refutes a universal claim. It compares the **entire** negated type, not a
name, an implication obtained by dropping a premise, or an example found by search.

| Ledger row | State | Upstream file, declaration | Lean refutation | Positive result |
|---|---|---|---|---|
| L04-C12 | PARTIAL | Differentiability:1364, `L4.isDifferentiable_of_represents_differentiable_stronglyIncreasing_quasiconcave` | [`HolmstromRefutations.L04.L04_C12_false`](Wedge.lean#L283) | `wedge_iff`, `regularize_residues` |
| H79-R3-conc | STATED | DichotomousContract:66, `S.exists_dichotomousContract_of_valuable_of_riskAverse_of_concave` | [`HolmstromRefutations.H79.R3_conc_false`](Dichotomy.lean#L265) | `binary_repair`, `two_signals`, `lossless_iff` |
| H79-R1 | STATED | NonseparableValueOfInformation:31, `GS.valuable_of_informative` | [`HolmstromRefutations.R1.R1_false`](Escape.lean#L396) | `bounded_repair`; see also `tail_really_fails` |
| H79-P3 | STATED | ValueOfInformation:50, `S.valuable_iff_informative` | [`HolmstromRefutations.P3.P3_false`](Prop3.lean#L30) | [`HolmstromRefutations.Repair.P3_repair`](Repair.lean#L67) |
| H79-R4-P-conc | STATED | ValueOfAdditionalSignal:60, `S.valuable_given_iff_informative_given_of_riskAverse` | [`HolmstromRefutations.P3.R4_P_conc_false`](Prop3.lean#L62) | [`HolmstromRefutations.Repair.R4_repair`](Repair.lean#L84) |

| Companion, not another open row | Exact upstream target | Lean refutation |
|---|---|---|
| L04-C12 non-origin residue | `L4.aux_residue_nonorigin_witness`, Differentiability:1279–1286 | `HolmstromRefutations.L04.residue_false` |
| H79-R3, BOOK-ISSUE | `S.exists_dichotomousContract_of_valuable`, DichotomousContract:40 | `HolmstromRefutations.H79.R3_false` |
| H79-R4-P, BOOK-ISSUE | `S.valuable_given_iff_informative_given`, ValueOfAdditionalSignal:34 | `HolmstromRefutations.P3.R4_P_false` |
| H79-P3 unconfined CE | `S.aux_gen_ce_integrable_residual_unconfined`, CertaintyEquivalentRule:2852–2912 | [`HolmstromRefutations.P3.CE2912_false`](Residues.lean#L49) |
| H79-R4 unconfined CE | `S.aux_r4_ce_integrable_residual_unconfined`, AdditionalSignalCertaintyEquivalent:2622–2699 | [`HolmstromRefutations.P3.CE2699_false`](Residues.lean#L141) |

**H79-R4** itself is the completed definition `IsInformativeGiven`, not a false
theorem. **H79-P3-fin** assumes a finitely carried reference measure. Our
counterexample has countably infinite, unbounded output support and does not apply
to that result. The two CE gaps are distinct Lean declarations, not a single
proof reused by definitional equality.

## 2. The three original constructions

### L04-C12 — a flat utility need not give a priceable preference

The hypotheses are `Represents w u`, `IsDifferentiableUtility u`,
`IsStronglyIncreasingOnOrthant u` and `IsQuasiconcaveOnOrthant u` on the
nonnegative orthant. The utility notion is the upstream gradient-field limit
along each feasible line. The **preference** conclusion requires the full set
of improving directions at each bundle to equal the feasible directions of
strictly positive value for some nonnegative price vector.

At the strictly positive bundle (1,1), write z = x − (1,1) and take

    uθ(x) = [2(z₁+z₂) − θ ‖z‖₂]³,     0 ≤ θ < 2.

The inner function is concave and strictly increasing under coordinatewise
dominance. Cubing preserves the order and makes the directional derivatives at
the apex zero. Improvement there requires 2(d₁+d₂) > θ‖d‖₂. For θ > 0 set K = 2/θ:
(1+K,−K) and (−K,1+K) both fail, yet their sum (1,1) improves. No linear
functional has that sign pattern. This disproves the conclusion, not merely
the proposed gradient witness. At θ = 0 constant prices (1,1) work everywhere.

`regularize_residues` is general in dimension. Given the four hypotheses with
a specific gradient g, it suffices that at each non-origin x with x·g(x)=0
one can choose a possibly different representing, strongly increasing,
quasiconcave utility with a gradient field p and x·p(x)>0.

### H79-R3-conc — three signal values defeat every fixed binary cut

The original hypotheses are a payoff-only second best, unique best response,
interiority and `LikelihoodRatioContinuous` (including action accumulation
and the within-action density derivative). Assume a strictly Pareto improving
full contract exists. The repaired target additionally imposes: twice
differentiable U with U″<0; twice differentiable G with G″≤0; integrable
density of mass one; a.e. positive support at each action; positive marginal
disutility; nonpositive CDF derivative; preconnected actions; U′≥0 throughout
the a.e. wage band; footnote 21's all-or-none score condition; and strict
baseline band interior. Both signatures fail.

In [Atoms](Atoms.lean) and [Dichotomy](Dichotomy.lean), b∈(−1,1),
c=−1, d=1, H̄=0, U(z)=G(z)=2z−z²/4 and s(x)=x/2. Low output 0 has one
signal. At output 2 three masses sum to p=(2+b)/4:

    p/3 + (2r+w)/240,   p/3 + 2r/240,   p/3 + (−4r−w)/240,
    r=b+b²−b³,  w=b(1−b)²(1+b),  gap=b²(1−b²)/28000,  V=7p/4+gap.

The baseline agent objective is −gap, uniquely maximized at 0. Repeating any
high wage forces the objective to have the form C+Db+T(r+qw)−gap with
q∈{0,1/4,1/2}. For 0<b<1, b≤r+qw≤1: the projected point lies in the triangle
generated by the origin and the two limiting endpoints. Continuity bounds the
endpoint values by any attained global maximum; the strictly positive gap
rules out a positive maximizer. For b≤0 the welfare bound 7p/4−gap precludes
a principal gain under participation. This also certifies the second best.

Full high-state utilities 7/4+(1/100,−1/100,0) cancel the r term.
The resulting objective (1−b²)(7b−13b²)/168000 is globally maximized at 1/4,
with agent gain 3/573440 and principal value strictly above 7/8.

A fixed **measurable** cut E works if the signal can be recovered a.e. from
(x,1_E). This is `Decodes`, not a requirement of two global signals.
`two_signals` gives the two-value corollary with measurable singletons;
`lossless_iff` equates decoding with representing **every** rule a.e. on a
fixed cut for signals in Fin n → ℝ. It is not a necessary condition for the
existence of just one profitable binary rule.

### H79-R1 — bounded output, but the best response escapes

The nonseparable signature requires `Density`, `DerivsWellDefined`,
`FaNonpos`, `InFootnote21Class`, `PrincipalConcave`, payoff-only second best
with unique interior best response, `StrictlyInsideBand`,
`PrincipalMarginalUtilityPos`, preconnected actions, `AgentRiskAverse`,
`MarginalDisutilityPos`, `AgentMarginalUtilityPosAt`,
`AgentMarginalUtilityDifferentiableAt`, `AgentChoiceWellSeparated`, both
quadratic bounds, `DiffUnderIntegralAt`, `ZeroFreeAlongActions`, and
informativeness. In particular H is strictly concave in wealth at every
action, decreasing in action at every wealth, with positive differentiable
wealth marginal at the baseline. The integral derivative tests freeze H at
the baseline action when differentiating its density-weighted expectation.

[Barrier](Barrier.lean) and [Escape](Escape.lean) use three atoms,
b∈(−1/100,1), output 0 or 1, c=−1, d=1/100, H̄=89/80, G=id, s(x)=x.
The high probability is p=(3+b)/4; its conditional true bit has probability
1/2+b/1000. Set k=1/20+73b/50 and

    P(z,b) = 1 / (√(z²+(1−b)²)+z),
    H(w,b) = 2w−w²/2−(b+b²)/100−k P(10000w,b)+p k P(10000,b).

At zero wage the low-state contribution from the singular term is exactly
−k/4, tending to −151/400, **not zero**. The baseline objective is
89/80−b²/100. With a nonpositive low wage a concavity bound prevents principal
gain. With a positive low wage participation forces both high wages above 1/5;
the objective then extends continuously to the excluded endpoint, whose value
beats any participating action. No such action is an argmax. No argument
substitutes b=1 at the singular zero wage.

`bounded_repair` uses the stated hypotheses other than explicit uniqueness,
plus |x|≤X a.e. and `auxR1RouteF a`: for each m and ρ>0 the absolute wealth
marginal of H is uniformly bounded on w∈[c,m], b∈A with b≥a+ρ.
`tail_really_fails` proves the negation of precisely this condition for the
example. Bounded output alone does not provide it.

## 3. H79-P3 and H79-R4: common hypotheses and the counterexample

### The quantifiers matter

In the separable model, `InClass σ` requires c≤σ≤d+x a.e. **and**
integrability of U(σ)f at **every** action. `IsFeasible σ b` also requires
integrability of G(x−σ)f at the **implemented** action b, participation and
a global agent argmax. Second best compares all feasible reduced rules.
Strict dominance requires the full rule to be in class, principal integrability
at the proposed best response and strict gains for both parties. The agent
objective is E_b U(σ)−V(b). No infinite expectation is treated as a real profit.

The exact P3 list is `Standing` (U″<0, G″≤0 with both first and second
derivatives, unit integrable density, positive support, accumulation and two
within-action density derivatives), `MarginalDisutilityPos`, `FaNonpos`,
`FaNegSomewhere` at every action, `InFootnote21Class`, `IsSecondBest`,
unique interior baseline response, `StrictlyInsideBand`,
`PrincipalMarginalUtilityPos`, `IsPreconnected A`,
`AgentMarginalUtilityNonneg`, `AgentChoiceWellSeparated`,
`AgentChoiceQuadraticGrowth`, `AgentChoiceQuadraticLowerBound`,
`DiffUnderIntegralAt` and `ZeroFreeAlongActions` (one a.e. set for all actions).
The quadratic conditions bound the local agent loss above and below by
positive multiples of squared distance; separation is uniform away from
the baseline. The differentiation conditions include the action derivatives
of all CDFs, total mass and the two fixed-rule payoff integrals.

H79-R4-P-conc uses (x,y₁) for the reduced rule and the corresponding `Given`
predicates for second best, score, band, separation, quadratic bounds and
integral differentiation. Its premises list U/G curvature, density and
action derivatives individually, require the same V′, CDF weak sign, unique
interior response, G′, U′, connectedness and simultaneous positivity, and
do **not** require `FaNegSomewhere`. The `Given` factorization is
f(x,(y₁,y₂),b)=h(x,y₁,b)g(x,y₁,y₂) a.e. at each b. We use the permitted
singleton first signal. The book-record version H79-R4-P imposes only
second best given the first signal, uniqueness and interiority.

### The law

The declarations are under `HolmstromRefutations.P3`. Use natural indices n≥0. Put

    A = (−1/100, 1/8),     p(b)=1/2+b,     H̄=3ℓ/2,     ℓ=log 2,
    c=1, d=0, G=id,       U(w)=log w for w≥1,
    U(w)=(w−1)−(w−1)²/2 for w≤1.
    B=10⁹,   rₙ=2^(−n),   Tₙ=2^(6n),   Xₙ=exp(B+Tₙ),
    Qₙ=exp(−Tₙ),   Lₙ=Qₙ/(1000 Xₙ),   δₙ=rₙ/2.

The quadratic continuation matches both derivatives at 1. The reference
measure has unit atoms at 3 and 10 with bit false; at Xₙ it weights false
by δₙ and true by 1−δₙ. The signal type is Unit × Bool. For a threshold t,
write Dₜ(b)=max(b−t,0)³. Define

    o=1/64, j=1/16, H=Dₒ(b), J=Dⱼ(b),
    qₙ(b)=rₙ D_{1/8−rₙ/32}(b),      e(b)=H ΣQₙ + Σqₙ(b).

The density at 3 is 1−p−e, at 10 is p(1−ΣLₙ), and at Xₙ is

    mₙ(b)=p Lₙ + H Qₙ + qₙ(b).

It does not depend on the signal. The conditional randomizer is therefore
noninformative even though its distribution varies with output. The density
is strictly positive on every atom at every action. Probes qₙ are **locally
finite** at every b∈A; there is no need to differentiate a badly behaved
limit at the excluded endpoint. All transfers go from the low atom to higher
outputs. The CDF derivative is nonpositive everywhere and strictly negative
at cutoff 3. See [Tail](Tail.lean), [Probes](Probes.lean),
[Law](Law.lean) and [Regular](Regular.lean).

### Incentives and global optimality

Set s(3)=2 and s=4 otherwise. The signal rule `noise` agrees at 3 and 10;
at Xₙ it pays 1 on false and Xₙ on true. Write

    μ=10(1−ΣLₙ)+ΣLₙXₙ,     k=2(μ−5),
    gₙ=(1−δₙ)(B+Tₙ),        zₙ=gₙ−2ℓ,
    α=ΣLₙ zₙ,   λ=ΣQₙ zₙ,   F=10⁹(λ+100).
    V(b)=ℓ b+k b²/2+ℓ e(b)+Σqₙ(b)zₙ+F J.

Here 9≤k≤11, 0≤α≤1 and λ≥10⁸. V′>0. Baseline utility is
H̄−kb²/2−Σqₙzₙ−FJ. Its maximum is attained uniquely at 0, with separation
and the required two quadratic bounds. The baseline principal gets 1+k/4.

**Light actions b≤o.** Conditional on not being low, the output law is
fixed. At a deterministic best response the first-order *necessary* condition
says that conditional high utility minus low utility equals ℓ+kb, including at
o because the cubic transfer has zero derivative there. Participation bounds
the low and high utilities below by ℓ−kb/2−kb²/2 and 2ℓ+kb/2−kb²/2.
The log tangents at wages 2 and 4 bound expected wages below. Subtracting
from expected output leaves the principal at most the baseline minus
kb²(3/2−b). See [`light_opt`](Light.lean). No first-order condition is
used as a substitute for global IC.

**Heavy actions b>o.** Suppose any in-class deterministic t has integrable
principal payoff at such a b. Nonnegative summands mₙ(b)(Xₙ−t(Xₙ)) must
tend to zero. But mₙ≥H Qₙ and QₙXₙ=exp(B)>0. Thus t(Xₙ)≥Xₙ/2 eventually;
some finite C covers all n in U(t(Xₙ))+C≥B+Tₙ. Relative to the lottery,
each atom then has a log-utility advantage of at least δₙTₙ−C. At

    bₙ=1/8−rₙ/64,   qₙ(bₙ)δₙTₙ = 2ⁿ/(2·64³) → ∞.

The same C covers low and ordinary high outputs. The lottery's **net**
utility is bounded below uniformly, so the deterministic rule's net utility
is unbounded above along the probes. It has no best response anywhere.
[`unbounded_agent`](Heavy.lean) proves precisely this, and `second`
combines the two regimes to verify the global payoff-only second best.

**Why noise works.** The lottery earns conditional principal residual
δₙ(Xₙ−1). Its heavy component is summable since QₙδₙXₙ=δₙ exp(B).
The light part has a finite first moment, the probes are locally finite,
and even U(d+x)f is integrable at every action. The agent's net utility
under noise is

    H̄ + p(b) α − k b²/2 + H λ − F J.

The gain exceeds 2 at j and is at most 1 for b≤o or b≥3/32. Continuity
on [o,3/32] gives an attained global best response in the heavy region.
Every tail conditional residual is at least 6, so principal payoff there
is at least 1+5p(b)>1+k/4. Both parties gain strictly. See
[Noise](Noise.lean), `noisy_opt`, `noisy_better`, `valuable`.

**Where the CE proof fails.** A specific CE pays 2, 4 and exp(gₙ) at
3, 10 and Xₙ respectively. `ce_identity` and `ce_matches` establish the
conditional and all-action utility identities; `explicit_ce_breaks` shows
that IC survives and principal integrability fails. The CE's heavy summands
include H exp(B)[1−exp(−δₙ(B+Tₙ))], which do not vanish. More strongly,
`any_matching_rule_fails` excludes every in-class payoff rule matching the
utility schedule, not just a particular inverse or conditional-expectation
version. `CE_failure` also uses the original upstream CE constructor.

The exact unconfined lemmas have additional hypotheses. [Residues](Residues.lean)
constructs the actual lower comparison function L using the respective
conditional Jensen results, supplies the weighted marginal-ratio integral at
the baseline, vanishing marginal infimum, light baseline, heavy candidate and
strict action ordering. The additional-signal proof also supplies the
required sigma-algebra, measurable likelihood ratios and conditional identity.
The bounded-ceiling/compact cases fail. The confinement, tail-gap and
deterrence exclusions follow from the checked upstream impossibility lemmas
for confined or deterred heavy implementations. Thus neither residual is
rescued by its negative side conditions. The proof does not call either
unproved residual, by name or transitively.

### A common positive repair

[`HolmstromRefutations.Repair.Envelope`](Repair.lean) requires G(x−c)f_b integrable at each
action b **implemented by some feasible full rule**. It imposes no condition
at other actions. It follows, for example, from finite output first moments
at all actions (`of_first_moments`), or from U′ uniformly bounded below by
a positive constant on [c,∞) (`of_positive_slope`), with standing and G′
hypotheses as stated there. `purify` takes a general observation map and
returns a feasible reduced rule preserving the entire agent objective and
weakly improving principal value. `P3_repair` and `R4_repair` use the
corresponding upstream hypotheses with this envelope, omitting explicit
uniqueness and the strict CDF-derivative premise; the H79-R4 repair packages curvature,
density, support and derivatives as `Standing`. No compactness is needed.
This is sufficient, not claimed necessary. `envelope_fails` and
`agent_top_integrable` distinguish the two tails in the example.
