/-
Holmström (1979), §5 "Value of information": *Remarks:* (4) — an additional signal `y₂` when a
signal `y₁` is already observed: the program (1)–(3) for a sharing rule on the payoff and `y₁`,
and strict Pareto dominance of such a rule by a sharing rule on the payoff, `y₁` and `y₂`.

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §2, printed p. 76; §4, printed p. 82; §5, printed pp. 83–84;
*Proposition 3.*, printed p. 84; *Remarks:* (4), printed p. 86. Full reference:
`papers/README.md`.

Faithfulness records: entries `H79-R4-P` and `H79-R4-P-conc` in
`ledger/paper-reference/Holmstrom1979.md`.
-/
import Papers.Holmstrom1979.SignalModel

open MeasureTheory Set

namespace Papers.Holmstrom1979

/-- A sharing rule on the payoff and the first signal `y₁`, read as a sharing rule on the payoff
and the signal `(y₁, y₂)`. -/
def payoffAndFirst {Y₁ Y₂ : Type*} (s : ℝ → Y₁ → ℝ) : ℝ → Y₁ × Y₂ → ℝ := fun x y => s x y.1

namespace SignalModel

variable {Y₁ Y₂ : Type*} [MeasurableSpace (Y₁ × Y₂)] (M : SignalModel (Y₁ × Y₂))

/-- `(s, a)`, with `s` a sharing rule on the payoff and `y₁`, is feasible, and no feasible pair
whose rule is on the payoff and `y₁` gives the principal a higher expected utility. -/
def IsSecondBestGiven (s : ℝ → Y₁ → ℝ) (a : ℝ) : Prop :=
  M.IsFeasible (payoffAndFirst s) a ∧ ∀ (s' : ℝ → Y₁ → ℝ) (a' : ℝ),
    M.IsFeasible (payoffAndFirst s') a' →
      M.principalEU (payoffAndFirst s') a' ≤ M.principalEU (payoffAndFirst s) a

/-- `(σ, a')` strictly Pareto dominates `(s, a)`, with `s` a sharing rule on the payoff and `y₁`:
`σ` is in the class, the principal's expected utility is integrable at `a'`, `a'` is a best
response of the agent to `σ`, and both the principal and the agent are strictly better off at
`(σ, a')` than at `(s, a)`. -/
def StrictlyParetoDominatesGiven (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ) (s : ℝ → Y₁ → ℝ) (a : ℝ) :
    Prop :=
  M.InClass σ ∧ Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') M.ν ∧
  Rubinstein.Lecture03.IsArgmax (M.agentEU σ) M.A a' ∧
  M.principalEU (payoffAndFirst s) a < M.principalEU σ a' ∧
  M.agentEU (payoffAndFirst s) a < M.agentEU σ a'

/-- `s(x, y₁)` lies strictly between `c` and `d + x` for `ν`-almost every `(x, (y₁, y₂))`. -/
def StrictlyInsideBandGiven (s : ℝ → Y₁ → ℝ) : Prop :=
  ∀ᵐ p ∂M.ν, M.c < s p.1 p.2.1 ∧ s p.1 p.2.1 < M.d + p.1

/-- For every `ε > 0` some `δ > 0` has
`agentEU (payoffAndFirst s) b + δ ≤ agentEU (payoffAndFirst s) a` at every action `b` with
`ε ≤ |b − a|`. -/
def AgentChoiceWellSeparatedGiven (s : ℝ → Y₁ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ b ∈ M.A, ε ≤ |b - a| →
    M.agentEU (payoffAndFirst s) b + δ ≤ M.agentEU (payoffAndFirst s) a

/-- For some `k > 0` and `r > 0`,
`agentEU (payoffAndFirst s) b + k·(b − a)² ≤ agentEU (payoffAndFirst s) a` at every action `b`
with `|b − a| ≤ r`. -/
def AgentChoiceQuadraticGrowthGiven (s : ℝ → Y₁ → ℝ) (a : ℝ) : Prop :=
  ∃ k > 0, ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
    M.agentEU (payoffAndFirst s) b + k * (b - a) ^ 2 ≤ M.agentEU (payoffAndFirst s) a

/-- For some `K > 0` and `r > 0`,
`agentEU (payoffAndFirst s) a − K·(b − a)² ≤ agentEU (payoffAndFirst s) b` at every action `b`
with `|b − a| ≤ r`. -/
def AgentChoiceQuadraticLowerBoundGiven (s : ℝ → Y₁ → ℝ) (a : ℝ) : Prop :=
  ∃ K > 0, ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
    M.agentEU (payoffAndFirst s) a - K * (b - a) ^ 2 ≤ M.agentEU (payoffAndFirst s) b

/-- At `(s, a)`, with `s` a sharing rule on the payoff and `y₁`: `fa (·, ·, a)`,
`U(s(x, y₁))·fa (x, y, a)` and `G(x − s(x, y₁))·fa (x, y, a)` are `ν`-integrable; and the
derivatives in the action, within `A`, of `payoffDist t` at every `t`, of the total mass, of
`∫ U(s(x, y₁)) f(x, y, ·) dν` and of `principalEU (payoffAndFirst s)` are the `ν`-integrals of
`fa (·, ·, a)` against the same integrands. -/
def DiffUnderIntegralAtGiven (s : ℝ → Y₁ → ℝ) (a : ℝ) : Prop :=
  Integrable (fun p => M.fa p.1 p.2 a) M.ν ∧
  Integrable (fun p => M.U (s p.1 p.2.1) * M.fa p.1 p.2 a) M.ν ∧
  Integrable (fun p => M.G (p.1 - s p.1 p.2.1) * M.fa p.1 p.2 a) M.ν ∧
  (∀ t, HasDerivWithinAt (fun b => M.payoffDist t b)
    (∫ p in Prod.fst ⁻¹' Iic t, M.fa p.1 p.2 a ∂M.ν) M.A a) ∧
  HasDerivWithinAt (fun b => ∫ p, M.f p.1 p.2 b ∂M.ν) (∫ p, M.fa p.1 p.2 a ∂M.ν) M.A a ∧
  HasDerivWithinAt (fun b => ∫ p, M.U (s p.1 p.2.1) * M.f p.1 p.2 b ∂M.ν)
    (∫ p, M.U (s p.1 p.2.1) * M.fa p.1 p.2 a ∂M.ν) M.A a ∧
  HasDerivWithinAt (fun b => M.principalEU (payoffAndFirst s) b)
    (∫ p, M.G (p.1 - s p.1 p.2.1) * M.fa p.1 p.2 a ∂M.ν) M.A a

/-- `Eq16At a`'s definiens with `h̄` a function of the payoff and `y₁`: some `h̄` equals
`fa/f` at the action `a` for `ν`-almost every `(x, (y₁, y₂))`. -/
def Eq16GivenAt (a : ℝ) : Prop :=
  ∃ hbar : ℝ → Y₁ → ℝ, ∀ᵐ p ∂M.ν, M.fa p.1 p.2 a / M.f p.1 p.2 a = hbar p.1 p.2.1

/-- `Eq16GivenAt` at every action of `A` or at none. -/
def InFootnote21ClassGiven : Prop :=
  (∀ a ∈ M.A, M.Eq16GivenAt a) ∨ ∀ a ∈ M.A, ¬ M.Eq16GivenAt a

end SignalModel

end Papers.Holmstrom1979
