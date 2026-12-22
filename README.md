# Counterexamples in preference and agency theory

This is the Lean **4.36.0** comparison edition of five counterexamples.
The [companion 4.31.0 release](https://github.com/tonerio/formalecon_holmstrom_refutations/tree/bc93a75af93e04bc6d9739202e1db3ec2f1ec2ad)
includes the unmodified upstream-type comparison, detailed constructions,
two certainty-equivalent residuals and sufficient repairs. The two editions
test the same five principal claims. They are not separate discoveries.

## What fails

The [pinned ledger](https://github.com/formal-economics/formal-economics/blob/0747db1a64949b3b1d744fa76eb46898fca7d518/ledger/STATUS.md)
identifies one partial and four stated results. Each counterexample negates
the whole statement at universe zero, not an implication with weakened
premises. This suffices to refute the universally quantified statements.

| Row | Target and argument |
|---|---|
| L04-C12 | [`HolmstromRefutations.L04.L04_C12_false`](EconProof/Wedge.lean). At a flat point, neither of two directions improves but their sum does. No price vector has that sign pattern. |
| H79-R1 | [`HolmstromRefutations.R1.R1_false`](EconProof/Escape.lean). Output is bounded but the action set has an excluded endpoint. Participation and a principal gain would prevent attainment of a best response. |
| H79-R3-conc | [`HolmstromRefutations.H79.R3_conc_false`](EconProof/Dichotomy.lean). The high output has three signal values. The full rule improves strictly, but every binary cut repeats a wage and loses the improvement. |
| H79-P3 | [`HolmstromRefutations.P3.P3_false`](EconProof/Prop3.lean). The encoded equivalence between value and informativeness fails: a signal can be valuable without being informative. |
| H79-R4-P-conc | [`HolmstromRefutations.P3.R4_P_conc_false`](EconProof/Prop3.lean). The same direction fails given a singleton first signal. |

In the last two examples the compared statements negate the
equivalence and do not record which direction fails; the proof modules
exhibit value without informativeness (`strict_without_information` and
`strict_without_information_given`). The conditional signal law given output
is independent of action. The issue is integrability of the principal's
payoff after replacing the lottery by a deterministic rule, not a failure
of agent utility matching. The example has countable unbounded output
support; the finite-support variant is not refuted.

## Proof boundary

[Challenge.lean](Challenge.lean) depends only on Mathlib. It gives the
interface and exactly five theorem holes. [Solution.lean](Solution.lean)
imports the proof library, not the challenge. Its five statements use
the same vocabulary as the independent challenge. The hypotheses concern
this precise encoding, not every interpretation of the original works.

[Definitions](EconProof/Definitions.lean) extract only the relevant
vocabulary from Formal Economics at `0747db1a64949b3b1d744fa76eb46898fca7d518`.
The source modules are `Preferences`, `Indifference`, `Utility`,
`Satisficing`, `Monotonicity`, `AlgebraicLinearOrdering`, `Convexity` and
`Differentiability` in the Rubinstein lectures, and `SignalModel`,
`AdditionalSignalModel`, `Informativeness`, `DichotomousContract` and
`NonseparableSignalModel` in the Holmström library.
[Four supporting lemmas](EconProof/Lemmas.lean) come from
`Differentiability`, `ReferenceMeasure` and `NonseparableSignalModel`.
All are proved here. No upstream package or assumed economic theorem is used.

## Reproduction

Use Lean 4.36.0 with the committed manifest, Bash and Python 3:

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake --wfail build
lake env lean -j1 -DwarningAsError=true scripts/Audit.lean
lake env leanchecker -v Solution
scripts/verify-comparator.sh
```

The audit covers all declarations of the 16 solution modules, including
private ones. The last command runs Lean, con-ron in verified mode and
NanoDa on the five statements, one worker each.

[Formalization metadata](formalization.yaml) · [Notice](NOTICE) · [Apache-2.0](LICENSE)
