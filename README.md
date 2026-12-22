# Five counterexamples in Formal Economics

At [`0747db1a`](https://github.com/formal-economics/formal-economics/tree/0747db1a64949b3b1d744fa76eb46898fca7d518),
the ledger has one **PARTIAL** and four **STATED** rows. These Lean proofs
negate the five statements **as formalized**, with all their hypotheses.
They do not assert that every interpretation of the books or papers is false.

| Ledger row | Exact refutation | What breaks | Sufficient repair |
|---|---|---|---|
| L04-C12 | [`L04_C12_false`](Wedge.lean#L283) | A flat gradient can hide a nonlinear improvement cone. | [`regularize_residues`](Wedge.lean#L294) |
| H79-R1 | [`R1_false`](Escape.lean#L396) | With bounded output, the best response can escape to an excluded endpoint. | [`bounded_repair`](Escape.lean#L414) |
| H79-R3-conc | [`R3_conc_false`](Dichotomy.lean#L265) | A three-signal improvement need not survive any binary cut. | [`binary_repair`](Dichotomy.lean#L316) |
| H79-P3 | [`P3_false`](Prop3.lean#L30) · [`CE2912_false`](Residues.lean#L49) | Valuable need not imply informative. | [`P3_repair`](Repair.lean#L67) |
| H79-R4-P-conc | [`R4_P_conc_false`](Prop3.lean#L62) · [`CE2699_false`](Residues.lean#L141) | The same direction fails given an initial signal. | [`R4_repair`](Repair.lean#L84) |

The last two use a binary lottery whose law, conditional on output, does
not depend on action. Its certainty equivalent preserves the agent's entire
objective but loses integrability for the principal at the implemented
action. [An envelope at implementable actions](Repair.lean#L13) suffices
for both repairs. The example has unbounded countable support; it does not
refute the finite-support result. The two residual lemmas are **not** two
more ledger rows.

[Constructions and assumptions](CONSTRUCTIONS.md) ·
[All ten exact type comparisons](audit/negations.tsv) · [Provenance](NOTICE)

## Reproduce offline

A quick integrity and ledger check needs only Python 3.9 or newer. It does
not invoke Lean:

```sh
python3 -B reproduce.py --self-test
```

For the proofs, supply Git, the stock Lean **4.31.0** installation and
the prebuilt package directory for the committed
[upstream manifest](reference/lake-manifest.json). This includes Mathlib
`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. Package checkouts must retain
their Git metadata. For example, with a prebuilt checkout of the pinned
upstream revision:

```sh
export FE=/absolute/path/to/formal-economics
export FE_LEAN_TC="$(lean --print-prefix)"
export FE_PACKAGES="$FE/.lake/packages"
nice -n 10 python3 -B reproduce.py
nice -n 10 python3 -B reproduce.py --upstream "$FE"
```

The first proof command needs **no Formal Economics checkout** if the
dependencies are already staged. It compiles the 39 included reference
modules and 17 local modules, audits them, then uses `leanchecker` on all
56. Seven reference modules retain open signatures as propositions instead
of assumed proofs. In the second command the verifier requires the exact
Git revision and original file hashes. It builds the **unmodified** 39
modules instead, including their existing open declarations, then the
same local proofs. Only the 17 local modules are replayed in this mode.
In both modes the audit checks the complete negated types at universe zero,
which suffices to refute a universal assertion. It rejects dependencies
outside `propext`, `Classical.choice` and `Quot.sound`. See
[SealAudit.lean](SealAudit.lean) and [the axiom inventory](audit/axioms.tsv).

The script uses one worker and fresh temporary output, never invokes Lake
or a network client, and never loads prebuilt project proofs. The compiler
and dependency caches are not distributed. The reference ledger is a
snapshot, not an edit to upstream.

[Apache-2.0](LICENSE)
