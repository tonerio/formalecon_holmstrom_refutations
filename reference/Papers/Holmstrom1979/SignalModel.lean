/-
Holmström (1979), §4 "Optimal sharing rules based on additional information" and §5 "Value of
information": the model of §4 with a signal, the program (1)–(3) for a sharing rule on the payoff
alone, strict Pareto dominance by a sharing rule on payoff and signal, and footnote 21's class.

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §4, printed p. 82; §5, printed pp. 83–84. Full reference:
`papers/README.md`.

Faithfulness records: entries `H79-P3` and `H79-P3-fin` in
`ledger/paper-reference/Holmstrom1979.md`.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ClusterPt
import Rubinstein.Lecture03.Satisficing

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

/-- The data of the model of §4: the action set `A`, the reference measure `ν` on payoff-signal
pairs, the utilities `U`, `G`, the disutility `V`, the joint density-or-mass `f(x, y, a)` relative
to `ν` with `fa`, `faa`, the bounds `c`, `d`, and `H̄`. -/
structure SignalModel (Y : Type*) [MeasurableSpace Y] where
  /-- The action set. -/
  A : Set ℝ
  /-- The reference measure on payoff-signal pairs. -/
  ν : Measure (ℝ × Y)
  /-- The agent's utility of wealth. -/
  U : ℝ → ℝ
  /-- The agent's disutility of action. -/
  V : ℝ → ℝ
  /-- The principal's utility of wealth. -/
  G : ℝ → ℝ
  /-- The joint density-or-mass `f(x, y, a)`. -/
  f : ℝ → Y → ℝ → ℝ
  /-- `f_a(x, y, a)`. -/
  fa : ℝ → Y → ℝ → ℝ
  /-- `f_aa(x, y, a)`. -/
  faa : ℝ → Y → ℝ → ℝ
  /-- The lower bound `c` on the agent's share. -/
  c : ℝ
  /-- The constant `d` of the upper bound `d + x` on the agent's share. -/
  d : ℝ
  /-- The agent's guaranteed expected utility `H̄`. -/
  Hbar : ℝ

/-- A sharing rule on the payoff alone, read as a sharing rule on payoff and signal. -/
def payoffOnly {Y : Type*} (s : ℝ → ℝ) : ℝ → Y → ℝ := fun x _ => s x

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] (M : SignalModel Y)

/-- The model's standing assumptions. -/
structure Standing : Prop where
  /-- `U` is twice differentiable with `U″ < 0` everywhere. -/
  agent_riskAverse : Differentiable ℝ M.U ∧ Differentiable ℝ (deriv M.U) ∧
    ∀ w, deriv (deriv M.U) w < 0
  /-- `G` is twice differentiable with `G″ ≤ 0` everywhere. -/
  principal_concave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
    ∀ w, deriv (deriv M.G) w ≤ 0
  /-- At every action, `f` is `ν`-integrable with integral `1`. -/
  density : ∀ b ∈ M.A, Integrable (fun p => M.f p.1 p.2 b) M.ν ∧ ∫ p, M.f p.1 p.2 b ∂M.ν = 1
  /-- At every action, `f` is positive `ν`-almost everywhere. -/
  support : ∀ b ∈ M.A, ∀ᵐ p ∂M.ν, 0 < M.f p.1 p.2 b
  /-- Every action is an accumulation point of `A`, and at every action `fa` and `faa` are the
  first and second derivatives of `f` in the action, within `A`, at every `(x, y)`. -/
  derivs_wellDefined : ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ ∀ x y,
    HasDerivWithinAt (fun b' => M.f x y b') (M.fa x y b) M.A b ∧
    HasDerivWithinAt (fun b' => M.fa x y b') (M.faa x y b) M.A b

/-- `σ(x, y) ∈ [c, d + x]` for `ν`-almost every `(x, y)`, with `U(σ(x, y)) f(x, y, b)`
`ν`-integrable at every action `b`. -/
def InClass (σ : ℝ → Y → ℝ) : Prop :=
  (∀ᵐ p ∂M.ν, σ p.1 p.2 ∈ Icc M.c (M.d + p.1)) ∧
  ∀ b ∈ M.A, Integrable (fun p => M.U (σ p.1 p.2) * M.f p.1 p.2 b) M.ν

/-- `∫ G(x − σ(x, y)) f(x, y, b) dν` — the principal's expected utility under the action `b`. -/
noncomputable def principalEU (σ : ℝ → Y → ℝ) (b : ℝ) : ℝ :=
  ∫ p, M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 b ∂M.ν

/-- `∫ (U(σ(x, y)) − V(b)) f(x, y, b) dν` — the agent's expected utility under the action `b`. -/
noncomputable def agentEU (σ : ℝ → Y → ℝ) (b : ℝ) : ℝ :=
  ∫ p, (M.U (σ p.1 p.2) - M.V b) * M.f p.1 p.2 b ∂M.ν

/-- `σ` is in the class, the principal's expected utility is integrable at `a`, and `(σ, a)`
meets (2) and (3). -/
def IsFeasible (σ : ℝ → Y → ℝ) (a : ℝ) : Prop :=
  M.InClass σ ∧ Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a) M.ν ∧
  M.Hbar ≤ M.agentEU σ a ∧ Rubinstein.Lecture03.IsArgmax (M.agentEU σ) M.A a

/-- `(s, a)`, with `s` a sharing rule on the payoff alone, is feasible, and no feasible pair whose
rule is on the payoff alone gives the principal a higher expected utility. -/
def IsSecondBest (s : ℝ → ℝ) (a : ℝ) : Prop :=
  M.IsFeasible (payoffOnly s) a ∧ ∀ (s' : ℝ → ℝ) (a' : ℝ), M.IsFeasible (payoffOnly s') a' →
    M.principalEU (payoffOnly s') a' ≤ M.principalEU (payoffOnly s) a

/-- `(σ, a')` strictly Pareto dominates `(s, a)`: `σ` is in the class, the principal's expected
utility is integrable at `a'`, `a'` is a best response of the agent to `σ`, and both the principal
and the agent are strictly better off at `(σ, a')` than at `(s, a)`. -/
def StrictlyParetoDominates (σ : ℝ → Y → ℝ) (a' : ℝ) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  M.InClass σ ∧ Integrable (fun p => M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 a') M.ν ∧
  Rubinstein.Lecture03.IsArgmax (M.agentEU σ) M.A a' ∧
  M.principalEU (payoffOnly s) a < M.principalEU σ a' ∧
  M.agentEU (payoffOnly s) a < M.agentEU σ a'

/-- The distribution function of the payoff at the action `b`: the `ν`-integral of `f(·, ·, b)`
over the pairs whose payoff is at most `t`. -/
noncomputable def payoffDist (t b : ℝ) : ℝ :=
  ∫ p in Prod.fst ⁻¹' Iic t, M.f p.1 p.2 b ∂M.ν

/-- `V′ > 0` at every action. -/
def MarginalDisutilityPos : Prop :=
  ∀ b ∈ M.A, DifferentiableWithinAt ℝ M.V M.A b ∧ 0 < derivWithin M.V M.A b

/-- `F_a ≤ 0`: at every action and every payoff level, the distribution function of the payoff
has a nonpositive derivative in the action, within `A`. -/
def FaNonpos : Prop :=
  ∀ b ∈ M.A, ∀ t, ∃ D, HasDerivWithinAt (fun b' => M.payoffDist t b') D M.A b ∧ D ≤ 0

/-- At every action, the distribution function of the payoff has a negative derivative in the
action, within `A`, at some payoff level. -/
def FaNegSomewhere : Prop :=
  ∀ b ∈ M.A, ∃ t, ∃ D, HasDerivWithinAt (fun b' => M.payoffDist t b') D M.A b ∧ D < 0

/-- (16) at the action `a`: some function `h̄` of the payoff equals `f_a(x, y, a)/f(x, y, a)` for
`ν`-almost every `(x, y)`.

**Election** (`P-54`): the almost-every clause of (16) names no measure; the elected reading is
`ν`, the reference measure with respect to which `f(·,·,a)` is `F(·,·,a)`'s density-or-mass, and
the readings considered and not taken are Lebesgue measure on the `(x, y)`-plane and the law
`F(·,·,a)` at the action. -/
def Eq16At (a : ℝ) : Prop :=
  ∃ hbar : ℝ → ℝ, ∀ᵐ p ∂M.ν, M.fa p.1 p.2 a / M.f p.1 p.2 a = hbar p.1

/-- Footnote 21's class: (16) holds at every action of `A` or at none. -/
def InFootnote21Class : Prop :=
  (∀ a ∈ M.A, M.Eq16At a) ∨ ∀ a ∈ M.A, ¬ M.Eq16At a

/-- `s(x)` lies strictly between `c` and `d + x` for `ν`-almost every `(x, y)`. -/
def StrictlyInsideBand (s : ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂M.ν, M.c < s p.1 ∧ s p.1 < M.d + p.1

/-- `G′(x − t) > 0` for `ν`-almost every `(x, y)` and every share `t ∈ [c, d + x]`. -/
def PrincipalMarginalUtilityPos : Prop :=
  ∀ᵐ p ∂M.ν, ∀ t ∈ Icc M.c (M.d + p.1), 0 < deriv M.G (p.1 - t)

/-- `U′(t) ≥ 0` for `ν`-almost every `(x, y)` and every share `t ∈ [c, d + x]`. -/
def AgentMarginalUtilityNonneg : Prop :=
  ∀ᵐ p ∂M.ν, ∀ t ∈ Icc M.c (M.d + p.1), 0 ≤ deriv M.U t

/-- For every `ε > 0` some `δ > 0` has `agentEU (payoffOnly s) b + δ ≤ agentEU (payoffOnly s) a`
at every action `b` with `ε ≤ |b − a|`. -/
def AgentChoiceWellSeparated (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ b ∈ M.A, ε ≤ |b - a| →
    M.agentEU (payoffOnly s) b + δ ≤ M.agentEU (payoffOnly s) a

/-- For some `k > 0` and `r > 0`,
`agentEU (payoffOnly s) b + k·(b − a)² ≤ agentEU (payoffOnly s) a` at every action `b` with
`|b − a| ≤ r`. -/
def AgentChoiceQuadraticGrowth (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ k > 0, ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
    M.agentEU (payoffOnly s) b + k * (b - a) ^ 2 ≤ M.agentEU (payoffOnly s) a

/-- For some `K > 0` and `r > 0`,
`agentEU (payoffOnly s) a − K·(b − a)² ≤ agentEU (payoffOnly s) b` at every action `b` with
`|b − a| ≤ r`. -/
def AgentChoiceQuadraticLowerBound (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ K > 0, ∃ r > 0, ∀ b ∈ M.A, |b - a| ≤ r →
    M.agentEU (payoffOnly s) a - K * (b - a) ^ 2 ≤ M.agentEU (payoffOnly s) b

/-- At `(s, a)`: `fa (·, ·, a)`, `U(s(x))·fa (x, y, a)` and `G(x − s(x))·fa (x, y, a)` are
`ν`-integrable; and the derivatives in the action, within `A`, of `payoffDist t` at every `t`, of
the total mass, of `∫ U(s(x)) f(x, y, ·) dν` and of `principalEU (payoffOnly s)` are the
`ν`-integrals of `fa (·, ·, a)` against the same integrands. -/
def DiffUnderIntegralAt (s : ℝ → ℝ) (a : ℝ) : Prop :=
  Integrable (fun p => M.fa p.1 p.2 a) M.ν ∧
  Integrable (fun p => M.U (s p.1) * M.fa p.1 p.2 a) M.ν ∧
  Integrable (fun p => M.G (p.1 - s p.1) * M.fa p.1 p.2 a) M.ν ∧
  (∀ t, HasDerivWithinAt (fun b => M.payoffDist t b)
    (∫ p in Prod.fst ⁻¹' Iic t, M.fa p.1 p.2 a ∂M.ν) M.A a) ∧
  HasDerivWithinAt (fun b => ∫ p, M.f p.1 p.2 b ∂M.ν) (∫ p, M.fa p.1 p.2 a ∂M.ν) M.A a ∧
  HasDerivWithinAt (fun b => ∫ p, M.U (s p.1) * M.f p.1 p.2 b ∂M.ν)
    (∫ p, M.U (s p.1) * M.fa p.1 p.2 a ∂M.ν) M.A a ∧
  HasDerivWithinAt (fun b => M.principalEU (payoffOnly s) b)
    (∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) M.A a

/-- For `ν`-almost every `(x, y)`, `f(x, y, b) > 0` at every action `b`. -/
def ZeroFreeAlongActions : Prop :=
  ∀ᵐ p ∂M.ν, ∀ b ∈ M.A, 0 < M.f p.1 p.2 b

/-- Some finite set of payoff-signal pairs, each a measurable singleton, has a `ν`-null
complement. -/
def FinitelyCarried : Prop :=
  ∃ S : Finset (ℝ × Y), (∀ p ∈ S, MeasurableSet ({p} : Set (ℝ × Y))) ∧ M.ν (↑S)ᶜ = 0

end SignalModel

end Papers.Holmstrom1979
