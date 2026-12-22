/-
Holmström (1979), §5 "Value of information": *Remarks:* (1), printed p. 86 — the model of §4 with
the agent's utility function `H(w, a)` over wealth and action, the program (1)–(3) for a sharing
rule on the payoff alone in that model, and strict Pareto dominance by a sharing rule on payoff and
signal.

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §2, printed pp. 75–77; §4, printed p. 82; §5, printed pp. 83–86. Full
reference: `papers/README.md`.

Faithfulness records: entry `H79-R1` in `ledger/paper-reference/Holmstrom1979.md`, paired with
the declaration-free record `H79-R1-book` in the same file.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.Dini
import Papers.Holmstrom1979.InformativeSignalDominance
import Papers.Holmstrom1979.Informativeness
import Papers.Holmstrom1979.ReferenceMeasure
import Papers.Holmstrom1979.SignalModel
import Rubinstein.Lecture03.Satisficing

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

/-- The data of the model of §4 with the agent's utility `H(w, a)` over wealth and action: the
action set `A`, the reference measure `ν` on payoff-signal pairs, the utilities `H`, `G`, the joint
density-or-mass `f(x, y, a)` relative to `ν` with `fa`, `faa`, the bounds `c`, `d`, and `H̄`. -/
structure GeneralSignalModel (Y : Type*) [MeasurableSpace Y] where
  /-- The action set. -/
  A : Set ℝ
  /-- The reference measure on payoff-signal pairs. -/
  ν : Measure (ℝ × Y)
  /-- The agent's utility `H(w, a)` of wealth and action. -/
  H : ℝ → ℝ → ℝ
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

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)

/-- `σ(x, y) ∈ [c, d + x]` for `ν`-almost every `(x, y)`, with `H(σ(x, y), b) f(x, y, b)`
`ν`-integrable at every action `b`. -/
def InClass (σ : ℝ → Y → ℝ) : Prop :=
  (∀ᵐ p ∂M.ν, σ p.1 p.2 ∈ Icc M.c (M.d + p.1)) ∧
  ∀ b ∈ M.A, Integrable (fun p => M.H (σ p.1 p.2) b * M.f p.1 p.2 b) M.ν

/-- `∫ G(x − σ(x, y)) f(x, y, b) dν` — the principal's expected utility under the action `b`. -/
noncomputable def principalEU (σ : ℝ → Y → ℝ) (b : ℝ) : ℝ :=
  ∫ p, M.G (p.1 - σ p.1 p.2) * M.f p.1 p.2 b ∂M.ν

/-- `∫ H(σ(x, y), b) f(x, y, b) dν` — the agent's expected utility under the action `b`. -/
noncomputable def agentEU (σ : ℝ → Y → ℝ) (b : ℝ) : ℝ :=
  ∫ p, M.H (σ p.1 p.2) b * M.f p.1 p.2 b ∂M.ν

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

/-- At every action, `f` is `ν`-integrable with integral `1`. -/
def Density : Prop :=
  ∀ b ∈ M.A, Integrable (fun p => M.f p.1 p.2 b) M.ν ∧ ∫ p, M.f p.1 p.2 b ∂M.ν = 1

/-- The distribution function of the payoff at the action `b`: the `ν`-integral of `f(·, ·, b)`
over the pairs whose payoff is at most `t`. -/
noncomputable def payoffDist (t b : ℝ) : ℝ :=
  ∫ p in Prod.fst ⁻¹' Iic t, M.f p.1 p.2 b ∂M.ν

/-- `F_a ≤ 0`: at every action and every payoff level, the distribution function of the payoff
has a nonpositive derivative in the action, within `A`. -/
def FaNonpos : Prop :=
  ∀ b ∈ M.A, ∀ t, ∃ D, HasDerivWithinAt (fun b' => M.payoffDist t b') D M.A b ∧ D ≤ 0

/-- Every action is an accumulation point of `A`, and at every action `fa` and `faa` are the
first and second derivatives of `f` in the action, within `A`, at every `(x, y)`. -/
def DerivsWellDefined : Prop :=
  ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ ∀ x y,
    HasDerivWithinAt (fun b' => M.f x y b') (M.fa x y b) M.A b ∧
    HasDerivWithinAt (fun b' => M.fa x y b') (M.faa x y b) M.A b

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

/-- `G` is twice differentiable with a nonpositive second derivative at every wealth. -/
def PrincipalConcave : Prop :=
  Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧ ∀ w, deriv (deriv M.G) w ≤ 0

/-- `s(x)` lies strictly between `c` and `d + x` for `ν`-almost every `(x, y)`. -/
def StrictlyInsideBand (s : ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂M.ν, M.c < s p.1 ∧ s p.1 < M.d + p.1

/-- `G′(x − t) > 0` for `ν`-almost every `(x, y)` and every share `t ∈ [c, d + x]`. -/
def PrincipalMarginalUtilityPos : Prop :=
  ∀ᵐ p ∂M.ν, ∀ t ∈ Icc M.c (M.d + p.1), 0 < deriv M.G (p.1 - t)

/-- At every action `b`, `H(·, b)` is twice differentiable with a negative second derivative at
every wealth. -/
def AgentRiskAverse : Prop :=
  ∀ b ∈ M.A, Differentiable ℝ (fun w => M.H w b) ∧ Differentiable ℝ (deriv (fun w => M.H w b)) ∧
    ∀ w, deriv (deriv (fun w => M.H w b)) w < 0

/-- At every wealth `w` and every action `b`, `H(w, ·)` is differentiable within `A` at `b` with a
negative derivative. -/
def MarginalDisutilityPos : Prop :=
  ∀ w, ∀ b ∈ M.A, DifferentiableWithinAt ℝ (fun b' => M.H w b') M.A b ∧
    derivWithin (fun b' => M.H w b') M.A b < 0

/-- The derivative of `H(·, a)` at `s(x)` is positive for `ν`-almost every `(x, y)`. -/
def AgentMarginalUtilityPosAt (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ᵐ p ∂M.ν, 0 < deriv (fun w => M.H w a) (s p.1)

/-- The derivative of `H(·, b)` at the wealth `w`, as a function of `(w, b)`, is differentiable
within `ℝ × A` at `(s(x), a)` for `ν`-almost every `(x, y)`. -/
def AgentMarginalUtilityDifferentiableAt (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ᵐ p ∂M.ν, DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => deriv (fun w => M.H w q.2) q.1)
    (univ ×ˢ M.A) (s p.1, a)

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

/-- At `(s, a)`: `fa (·, ·, a)`, `H(s(x), a)·fa (x, y, a)` and `G(x − s(x))·fa (x, y, a)` are
`ν`-integrable; and the derivatives in the action, within `A`, of `payoffDist t` at every `t`, of
the total mass, of `∫ H(s(x), a) f(x, y, ·) dν` and of `principalEU (payoffOnly s)` are the
`ν`-integrals of `fa (·, ·, a)` against the same integrands. -/
def DiffUnderIntegralAt (s : ℝ → ℝ) (a : ℝ) : Prop :=
  Integrable (fun p => M.fa p.1 p.2 a) M.ν ∧
  Integrable (fun p => M.H (s p.1) a * M.fa p.1 p.2 a) M.ν ∧
  Integrable (fun p => M.G (p.1 - s p.1) * M.fa p.1 p.2 a) M.ν ∧
  (∀ t, HasDerivWithinAt (fun b => M.payoffDist t b)
    (∫ p in Prod.fst ⁻¹' Iic t, M.fa p.1 p.2 a ∂M.ν) M.A a) ∧
  HasDerivWithinAt (fun b => ∫ p, M.f p.1 p.2 b ∂M.ν) (∫ p, M.fa p.1 p.2 a ∂M.ν) M.A a ∧
  HasDerivWithinAt (fun b => ∫ p, M.H (s p.1) a * M.f p.1 p.2 b ∂M.ν)
    (∫ p, M.H (s p.1) a * M.fa p.1 p.2 a ∂M.ν) M.A a ∧
  HasDerivWithinAt (fun b => M.principalEU (payoffOnly s) b)
    (∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) M.A a

/-- For `ν`-almost every `(x, y)`, `f(x, y, b) > 0` at every action `b`. -/
def ZeroFreeAlongActions : Prop :=
  ∀ᵐ p ∂M.ν, ∀ b ∈ M.A, 0 < M.f p.1 p.2 b

-- (Internal helper, not a book item.)
noncomputable def auxR1Shadow (a : ℝ) : SignalModel Y where
  A := M.A
  ν := M.ν
  U := fun w => M.H w a
  V := fun b => b
  G := M.G
  f := M.f
  fa := M.fa
  faa := M.faa
  c := M.c
  d := M.d
  Hbar := M.Hbar

-- (Internal helper, not a book item.)
lemma aux_r1_shadow_standing (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hGconc : M.PrincipalConcave) (hconc : M.AgentRiskAverse) (hzf : M.ZeroFreeAlongActions)
    {a : ℝ} (ha : a ∈ M.A) : (M.auxR1Shadow a).Standing where
  agent_riskAverse := hconc a ha
  principal_concave := hGconc
  density := hdens
  support := fun b hb => hzf.mono fun _ hp => hp b hb
  derivs_wellDefined := hderiv

-- (Internal helper, not a book item.)
lemma aux_r1_integral_fa (hdens : M.Density) {s : ℝ → ℝ} {a : ℝ} (hinterior : a ∈ interior M.A)
    (hreg : M.DiffUnderIntegralAt s a) : ∫ p, M.fa p.1 p.2 a ∂M.ν = 0 := by
  have hA : M.A ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp hinterior
  have h2 : HasDerivWithinAt (fun b => ∫ p, M.f p.1 p.2 b ∂M.ν) 0 M.A a :=
    (hasDerivWithinAt_const a M.A (1 : ℝ)).congr_of_mem (fun b hb => (hdens b hb).2)
      (interior_subset hinterior)
  exact (uniqueDiffWithinAt_of_mem_nhds hA).eq_deriv _ hreg.2.2.2.2.1 h2

-- (Internal helper, not a book item.)
lemma aux_r1_lowerTail_fa (hFa : M.FaNonpos) {s : ℝ → ℝ} {a : ℝ} (hinterior : a ∈ interior M.A)
    (hreg : M.DiffUnderIntegralAt s a) (t : ℝ) :
    ∫ p in Prod.fst ⁻¹' Iic t, M.fa p.1 p.2 a ∂M.ν ≤ 0 := by
  obtain ⟨D, hD, hD0⟩ := hFa a (interior_subset hinterior) t
  have := (uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hinterior)).eq_deriv _
    (hreg.2.2.2.1 t) hD
  linarith

-- (Internal helper, not a book item.)
lemma aux_r1_strictAntiOn (hA : IsPreconnected M.A) (hH2 : M.MarginalDisutilityPos) (w : ℝ) :
    StrictAntiOn (fun b => M.H w b) M.A :=
  strictAntiOn_of_hasDerivWithinAt_neg (f' := fun b => derivWithin (fun b' => M.H w b') M.A b)
    (Real.convex_iff_isPreconnected.2 hA)
    (fun b hb => (hH2 w b hb).1.continuousWithinAt)
    (fun b hb => ((hH2 w b (interior_subset hb)).1.hasDerivWithinAt).mono interior_subset)
    (fun b hb => (hH2 w b (interior_subset hb)).2)

-- (Internal helper, not a book item.)
lemma aux_r1_concaveOn (hconc : M.AgentRiskAverse) {b : ℝ} (hb : b ∈ M.A) :
    ConcaveOn ℝ univ (fun w => M.H w b) := by
  obtain ⟨h1, h2, h3⟩ := hconc b hb
  exact concaveOn_univ_of_deriv2_nonpos h1 h2 fun x => by
    simpa [Function.iterate_succ] using (h3 x).le

-- (Internal helper, not a book item.)
lemma aux_r1_hasDerivAt_agentEU {s : ℝ → ℝ} {a : ℝ} (hinterior : a ∈ interior M.A)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a) :
    HasDerivAt (M.agentEU (payoffOnly s)) 0 a := by
  obtain ⟨k, hk, r, hr, h1⟩ := hquad
  obtain ⟨K, hK, r', hr', h2⟩ := hquadlb
  refine Papers.Holmstrom1979.aux_gen_hasDerivAt_zero_of_sq (K := K) ?_
  have hA : M.A ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp hinterior
  have hB : Metric.closedBall a (min r r') ∈ 𝓝 a :=
    Metric.closedBall_mem_nhds a (lt_min hr hr')
  filter_upwards [hA, hB] with b hbA hbB
  have hb : |b - a| ≤ min r r' := by simpa [Metric.mem_closedBall, Real.dist_eq] using hbB
  have e1 := h1 b hbA (hb.trans (min_le_left _ _))
  have e2 := h2 b hbA (hb.trans (min_le_right _ _))
  have hsq : 0 ≤ (b - a) ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

-- (Internal helper, not a book item.)
lemma aux_r1_not_eq16At (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave) (hconc : M.AgentRiskAverse)
    (hA : IsPreconnected M.A) (hzf : M.ZeroFreeAlongActions) (hinf : IsInformative M.A M.ν M.f)
    {a : ℝ} (ha : a ∈ M.A) : ¬ M.Eq16At a := by
  rcases h21 with hall | hnone
  · exact absurd (SignalModel.aux_gen_noninformative_of_eq16 (M := M.auxR1Shadow a)
      (M.aux_r1_shadow_standing hdens hderiv hGconc hconc hzf ha) hA hzf hall) hinf
  · exact hnone a ha

-- (Internal helper, not a book item.)
lemma aux_r1_H_ge_c (hconc : M.AgentRiskAverse) {s : ℝ → ℝ} {a : ℝ} (ha : a ∈ M.A)
    (hband : M.StrictlyInsideBand s) (hH1 : M.AgentMarginalUtilityPosAt s a) :
    ∀ᵐ p ∂M.ν, M.H M.c a ≤ M.H (s p.1) a := by
  filter_upwards [hband, hH1] with p hp h1
  have ht := Papers.Holmstrom1979.aux_gen_tangent_le (M.aux_r1_concaveOn hconc ha)
    (hconc a ha).1 (s p.1) M.c
  have : deriv (fun w => M.H w a) (s p.1) * (M.c - s p.1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith [hp.1])
  linarith

-- (Internal helper, not a book item.)
lemma aux_r1_aesm_H_a (hdens : M.Density) (hzf : M.ZeroFreeAlongActions) {s : ℝ → ℝ} {a : ℝ}
    (hsb : M.IsSecondBest s a) (ha : a ∈ M.A) :
    AEStronglyMeasurable (fun p : ℝ × Y => M.H (s p.1) a) M.ν := by
  have h1 := ((hsb.1.1.2 a ha).aestronglyMeasurable).div₀ (hdens a ha).1.aestronglyMeasurable
  refine h1.congr ?_
  filter_upwards [hzf] with p hp
  have := (hp a ha).ne'
  simp only [Pi.div_apply, payoffOnly]
  field_simp

-- (Internal helper, not a book item.)
lemma aux_r1_integrable_H_a_below (hdens : M.Density) (hconc : M.AgentRiskAverse)
    (hA : IsPreconnected M.A) (hH2 : M.MarginalDisutilityPos) (hzf : M.ZeroFreeAlongActions)
    {s : ℝ → ℝ} {a : ℝ} (hsb : M.IsSecondBest s a) (ha : a ∈ M.A)
    (hband : M.StrictlyInsideBand s) (hH1 : M.AgentMarginalUtilityPosAt s a)
    {b : ℝ} (hb : b ∈ M.A) (hba : b < a) :
    Integrable (fun p : ℝ × Y => M.H (s p.1) a * M.f p.1 p.2 b) M.ν := by
  refine integrable_of_le_of_le (g₁ := fun p => M.H M.c a * M.f p.1 p.2 b)
    (g₂ := fun p => M.H (s p.1) b * M.f p.1 p.2 b)
    ((M.aux_r1_aesm_H_a hdens hzf hsb ha).mul (hdens b hb).1.aestronglyMeasurable) ?_ ?_
    ((hdens b hb).1.const_mul _) (hsb.1.1.2 b hb)
  · filter_upwards [M.aux_r1_H_ge_c hconc ha hband hH1, hzf] with p hp hf
    exact mul_le_mul_of_nonneg_right hp (hf b hb).le
  · filter_upwards [hzf] with p hf
    exact mul_le_mul_of_nonneg_right (M.aux_r1_strictAntiOn hA hH2 (s p.1) hb ha hba).le
      (hf b hb).le

-- (Internal helper, not a book item.)
lemma aux_r1_ic_pos (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hconc : M.AgentRiskAverse) (hA : IsPreconnected M.A) (hH2 : M.MarginalDisutilityPos)
    (hzf : M.ZeroFreeAlongActions) {s : ℝ → ℝ} {a : ℝ} (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hH1 : M.AgentMarginalUtilityPosAt s a) (hquad : M.AgentChoiceQuadraticGrowth s a)
    (hreg : M.DiffUnderIntegralAt s a) :
    0 < ∫ p, M.H (s p.1) a * M.fa p.1 p.2 a ∂M.ν := by
  have hAn : M.A ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp hinterior
  have ha : a ∈ M.A := interior_subset hinterior
  set Ψ : ℝ → ℝ := fun b => ∫ p, M.H (s p.1) a * M.f p.1 p.2 b ∂M.ν with hΨdef
  set D := ∫ p, M.H (s p.1) a * M.fa p.1 p.2 a ∂M.ν with hDdef
  have hΨ : HasDerivAt Ψ D a := hreg.2.2.2.2.2.1.hasDerivAt hAn
  obtain ⟨k, hk, r, hr, hq⟩ := hquad
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hAn
  set ρ := min r₀ r / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  set t : ℕ → ℝ := fun n => -(ρ / ((n : ℝ) + 1)) with htdef
  have htneg : ∀ n, t n < 0 := fun n => by
    simp only [htdef]; have : 0 < ρ / ((n : ℝ) + 1) := by positivity
    linarith
  have htabs : ∀ n, |t n| ≤ ρ := fun n => by
    rw [abs_of_neg (htneg n)]; simp only [htdef, neg_neg]
    exact div_le_self hρpos.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have ht0 : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (htneg n).ne⟩
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ρ).neg
    rw [mul_zero, neg_zero] at h
    refine h.congr (fun n => ?_)
    simp only [htdef]
    ring
  set b : ℕ → ℝ := fun n => a + t n with hbdef
  have hbA : ∀ n, b n ∈ M.A := fun n => hball (by
    simp only [Metric.mem_ball, Real.dist_eq, hbdef, add_sub_cancel_left]
    exact (htabs n).trans_lt (by
      have : min r₀ r ≤ r₀ := min_le_left _ _
      linarith))
  have hblt : ∀ n, b n < a := fun n => by simp only [hbdef]; linarith [htneg n]
  have hbr : ∀ n, |b n - a| ≤ r := fun n => by
    simp only [hbdef, add_sub_cancel_left]
    exact (htabs n).trans (by have : min r₀ r ≤ r := min_le_right _ _; linarith)
  have hb0 : Tendsto b atTop (𝓝 a) := by
    have := (tendsto_nhds_of_tendsto_nhdsWithin ht0).const_add a
    simpa [hbdef] using this
  -- the slope of Ψ
  have hQ : Tendsto (fun n => (t n)⁻¹ * (Ψ (a + t n) - Ψ a)) atTop (𝓝 D) := by
    have := hΨ.tendsto_slope_zero.comp ht0
    simpa [Function.comp_def, smul_eq_mul] using this
  -- the integrands
  set g : ℕ → ℝ × Y → ℝ := fun n p =>
    (M.H (s p.1) (b n) - M.H (s p.1) a) * M.f p.1 p.2 (b n) / (a - b n) with hgdef
  have hHa : ∀ n, Integrable (fun p : ℝ × Y => M.H (s p.1) a * M.f p.1 p.2 (b n)) M.ν :=
    fun n => M.aux_r1_integrable_H_a_below hdens hconc hA hH2 hzf hsb ha hband hH1 (hbA n)
      (hblt n)
  have hHb : ∀ n, Integrable (fun p : ℝ × Y => M.H (s p.1) (b n) * M.f p.1 p.2 (b n)) M.ν :=
    fun n => hsb.1.1.2 (b n) (hbA n)
  have hgint : ∀ n, Integrable (g n) M.ν := fun n => by
    refine ((hHb n).sub (hHa n)).div_const (a - b n) |>.congr (Eventually.of_forall fun p => ?_)
    simp only [hgdef, Pi.sub_apply]; ring
  have hgnn : ∀ n, 0 ≤ᵐ[M.ν] g n := fun n => by
    filter_upwards [hzf] with p hp
    have h1 := M.aux_r1_strictAntiOn hA hH2 (s p.1) (hbA n) ha (hblt n)
    have h2 := hp (b n) (hbA n)
    have h3 : 0 < a - b n := by linarith [hblt n]
    simp only [hgdef]
    exact div_nonneg (mul_nonneg (by simp only at h1; linarith) h2.le) h3.le
  have hgle : ∀ n, ∫ p, g n p ∂M.ν ≤ (t n)⁻¹ * (Ψ (a + t n) - Ψ a) := fun n => by
    have hi : ∫ p, g n p ∂M.ν =
        (M.agentEU (payoffOnly s) (b n) - Ψ (b n)) / (a - b n) := by
      have : (fun p => g n p) = fun p => (M.H (s p.1) (b n) * M.f p.1 p.2 (b n) -
          M.H (s p.1) a * M.f p.1 p.2 (b n)) / (a - b n) := by
        funext p; simp only [hgdef]; ring
      rw [this, integral_div, integral_sub (hHb n) (hHa n)]
      rfl
    have hqb := hq (b n) (hbA n) (hbr n)
    have hAEa : M.agentEU (payoffOnly s) a = Ψ a := rfl
    have h3 : 0 < a - b n := by linarith [hblt n]
    rw [hi]
    have hsq : 0 ≤ k * (b n - a) ^ 2 := by positivity
    have h4 : (M.agentEU (payoffOnly s) (b n) - Ψ (b n)) / (a - b n) ≤
        (Ψ a - Ψ (b n)) / (a - b n) :=
      div_le_div_of_nonneg_right (by linarith) h3.le
    refine h4.trans (le_of_eq ?_)
    have htn : t n ≠ 0 := (htneg n).ne
    have hab : a - b n = -t n := by simp only [hbdef]; ring
    rw [hab]
    field_simp
    simp only [hbdef]
    ring
  -- the pointwise limit
  set ℓ : ℝ × Y → ℝ := fun p =>
    -derivWithin (fun b' => M.H (s p.1) b') M.A a * M.f p.1 p.2 a with hℓdef
  have hlim : ∀ p : ℝ × Y, Tendsto (fun n => g n p) atTop (𝓝 (ℓ p)) := fun p => by
    have h1 : Tendsto (fun n => (t n)⁻¹ * (M.H (s p.1) (a + t n) - M.H (s p.1) a)) atTop
        (𝓝 (derivWithin (fun b' => M.H (s p.1) b') M.A a)) := by
      have := (((hH2 (s p.1) a ha).1.hasDerivWithinAt).hasDerivAt hAn).tendsto_slope_zero.comp
        ht0
      simpa [Function.comp_def, smul_eq_mul] using this
    have h2 : Tendsto (fun n => M.f p.1 p.2 (b n)) atTop (𝓝 (M.f p.1 p.2 a)) :=
      (((hderiv a ha).2 p.1 p.2).1.continuousWithinAt.continuousAt hAn).tendsto.comp hb0
    have h3 := (h1.neg).mul h2
    refine h3.congr' (Eventually.of_forall fun n => ?_)
    simp only [hgdef, hbdef]
    rw [show a - (a + t n) = -t n by ring, div_eq_mul_inv]
    ring
  have hℓpos : ∀ᵐ p ∂M.ν, 0 < ℓ p := by
    filter_upwards [hzf] with p hp
    exact mul_pos (neg_pos.2 (hH2 (s p.1) a ha).2) (hp a ha)
  have hℓm : AEMeasurable ℓ M.ν :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (hgint n).aemeasurable)
      (Eventually.of_forall hlim)
  -- Fatou
  have hF := lintegral_liminf_le' (μ := M.ν) (u := atTop)
    (f := fun n p => ENNReal.ofReal (g n p))
    (fun n => (hgint n).aemeasurable.ennreal_ofReal)
  have hL : ∀ p, liminf (fun n => ENNReal.ofReal (g n p)) atTop = ENNReal.ofReal (ℓ p) :=
    fun p => ((ENNReal.continuous_ofReal.tendsto _).comp (hlim p)).liminf_eq
  have hR : ∀ n, ∫⁻ p, ENNReal.ofReal (g n p) ∂M.ν = ENNReal.ofReal (∫ p, g n p ∂M.ν) :=
    fun n => (ofReal_integral_eq_lintegral_ofReal (hgint n) (hgnn n)).symm
  simp only [hL, hR] at hF
  by_contra hD
  push Not at hD
  have hlim0 : Tendsto (fun n => ENNReal.ofReal ((t n)⁻¹ * (Ψ (a + t n) - Ψ a))) atTop
      (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto _).comp hQ
    rwa [Function.comp_def, ENNReal.ofReal_eq_zero.2 hD] at this
  have hle2 : liminf (fun n => ENNReal.ofReal (∫ p, g n p ∂M.ν)) atTop ≤ 0 := by
    calc liminf (fun n => ENNReal.ofReal (∫ p, g n p ∂M.ν)) atTop
        ≤ liminf (fun n => ENNReal.ofReal ((t n)⁻¹ * (Ψ (a + t n) - Ψ a))) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hgle n))
      _ = 0 := hlim0.liminf_eq
  have hz : ∫⁻ p, ENNReal.ofReal (ℓ p) ∂M.ν = 0 := le_antisymm (hF.trans hle2) bot_le
  rw [lintegral_eq_zero_iff' hℓm.ennreal_ofReal] at hz
  have hfalse : ∀ᵐ p ∂M.ν, False := by
    filter_upwards [hz, hℓpos] with p h1 h2
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1
    linarith
  have hν : M.ν = 0 := ae_eq_bot.mp (eventually_false_iff_eq_bot.mp hfalse)
  have h1 := (hdens a ha).2
  rw [hν, integral_zero_measure] at h1
  exact zero_ne_one h1

-- (Internal helper, not a book item.)
lemma aux_r1_deriv_between_chords {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ univ φ) (hd : Differentiable ℝ φ)
    {w₀ h w : ℝ} (hh : 0 < h) (hw : |w - w₀| < h) :
    (φ (w₀ + 2 * h) - φ (w₀ + h)) / h ≤ deriv φ w ∧
      deriv φ w ≤ (φ (w₀ - h) - φ (w₀ - 2 * h)) / h := by
  obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
  constructor
  · have h1 := hφ.slope_le_deriv (mem_univ w) (mem_univ (w₀ + h)) (by linarith) (hd w)
    have h2 := hφ.deriv_le_slope (mem_univ w) (mem_univ (w₀ + h)) (by linarith) (hd (w₀ + h))
    have h3 := hφ.slope_le_deriv (mem_univ (w₀ + h)) (mem_univ (w₀ + 2 * h)) (by linarith)
      (hd (w₀ + h))
    have e : w₀ + 2 * h - (w₀ + h) = h := by ring
    rw [slope_def_field, e] at h3
    linarith
  · have h1 := hφ.deriv_le_slope (mem_univ (w₀ - h)) (mem_univ w) (by linarith) (hd w)
    have h2 := hφ.slope_le_deriv (mem_univ (w₀ - h)) (mem_univ w) (by linarith) (hd (w₀ - h))
    have h3 := hφ.deriv_le_slope (mem_univ (w₀ - 2 * h)) (mem_univ (w₀ - h)) (by linarith)
      (hd (w₀ - h))
    have e : w₀ - h - (w₀ - 2 * h) = h := by ring
    rw [slope_def_field, e] at h3
    linarith

-- (Internal helper, not a book item.)
lemma aux_r1_chords_near {φ : ℝ → ℝ} {w₀ : ℝ} (hd : DifferentiableAt ℝ φ w₀) {ε : ℝ}
    (hε : 0 < ε) : ∃ h > 0,
      |(φ (w₀ + 2 * h) - φ (w₀ + h)) / h - deriv φ w₀| ≤ ε ∧
      |(φ (w₀ - h) - φ (w₀ - 2 * h)) / h - deriv φ w₀| ≤ ε := by
  have h1 := hd.hasDerivAt
  rw [hasDerivAt_iff_isLittleO] at h1
  have h2 := h1.def (c := ε / 3) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h2
  set h := δ / 3 with hhdef
  have hh : 0 < h := by positivity
  have key : ∀ u, |u| ≤ 2 * h →
      |φ (w₀ + u) - φ w₀ - u * deriv φ w₀| ≤ ε / 3 * |u| := by
    intro u hu
    have hdist : dist (w₀ + u) w₀ < δ := by
      rw [Real.dist_eq, add_sub_cancel_left]; linarith
    have := hball hdist
    simpa [Real.norm_eq_abs, smul_eq_mul, add_sub_cancel_left, mul_comm] using this
  refine ⟨h, hh, ?_, ?_⟩
  · have e1 := key h (by rw [abs_of_pos hh]; linarith)
    have e2 := key (2 * h) (by rw [abs_of_pos (by positivity)])
    rw [abs_of_pos hh] at e1
    rw [abs_of_pos (by positivity : (0:ℝ) < 2 * h)] at e2
    have hq : (φ (w₀ + 2 * h) - φ (w₀ + h)) / h - deriv φ w₀ =
        ((φ (w₀ + 2 * h) - φ w₀ - 2 * h * deriv φ w₀) -
          (φ (w₀ + h) - φ w₀ - h * deriv φ w₀)) / h := by field_simp; ring
    rw [hq, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    have := abs_sub (φ (w₀ + 2 * h) - φ w₀ - 2 * h * deriv φ w₀)
      (φ (w₀ + h) - φ w₀ - h * deriv φ w₀)
    nlinarith
  · have e1 := key (-h) (by rw [abs_neg, abs_of_pos hh]; linarith)
    have e2 := key (-(2 * h)) (by rw [abs_neg, abs_of_pos (by positivity)])
    rw [abs_neg, abs_of_pos hh] at e1
    rw [abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 * h)] at e2
    have hq : (φ (w₀ - h) - φ (w₀ - 2 * h)) / h - deriv φ w₀ =
        ((φ (w₀ + -h) - φ w₀ - -h * deriv φ w₀) -
          (φ (w₀ + -(2 * h)) - φ w₀ - -(2 * h) * deriv φ w₀)) / h := by
      rw [← sub_eq_add_neg, ← sub_eq_add_neg]; field_simp; ring
    rw [hq, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    have := abs_sub (φ (w₀ + -h) - φ w₀ - -h * deriv φ w₀)
      (φ (w₀ + -(2 * h)) - φ w₀ - -(2 * h) * deriv φ w₀)
    nlinarith

-- (Internal helper, not a book item.)
lemma aux_r1_deriv_near (hconc : M.AgentRiskAverse) (hH2 : M.MarginalDisutilityPos)
    {b₀ : ℝ} (hb₀ : b₀ ∈ M.A) (w₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h > 0, ∀ᶠ b in 𝓝[M.A] b₀, b ∈ M.A → ∀ w, |w - w₀| < h →
      |deriv (fun w => M.H w b) w - deriv (fun w => M.H w b₀) w₀| ≤ ε := by
  obtain ⟨h, hh, hc1, hc2⟩ := aux_r1_chords_near (φ := fun w => M.H w b₀)
    ((hconc b₀ hb₀).1 w₀) (ε := ε / 2) (by positivity)
  have hcont : ∀ v, Tendsto (fun b => M.H v b) (𝓝[M.A] b₀) (𝓝 (M.H v b₀)) :=
    fun v => (hH2 v b₀ hb₀).1.continuousWithinAt
  have hη : 0 < ε * h / 8 := by positivity
  have hev : ∀ v, ∀ᶠ b in 𝓝[M.A] b₀, |M.H v b - M.H v b₀| < ε * h / 8 := fun v => by
    have := (hcont v).eventually (Metric.ball_mem_nhds (M.H v b₀) hη)
    filter_upwards [this] with b hb
    simpa [Metric.mem_ball, Real.dist_eq] using hb
  refine ⟨h, hh, ?_⟩
  filter_upwards [hev (w₀ + 2 * h), hev (w₀ + h), hev (w₀ - h), hev (w₀ - 2 * h)] with
    b e1 e2 e3 e4 hb w hw
  obtain ⟨l1, l2⟩ := aux_r1_deriv_between_chords (M.aux_r1_concaveOn hconc hb)
    (hconc b hb).1 (w₀ := w₀) hh hw
  have hl : |(M.H (w₀ + 2 * h) b - M.H (w₀ + h) b) / h -
      (M.H (w₀ + 2 * h) b₀ - M.H (w₀ + h) b₀) / h| ≤ ε / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    have := abs_sub (M.H (w₀ + 2 * h) b - M.H (w₀ + 2 * h) b₀) (M.H (w₀ + h) b - M.H (w₀ + h) b₀)
    have e : M.H (w₀ + 2 * h) b - M.H (w₀ + h) b - (M.H (w₀ + 2 * h) b₀ - M.H (w₀ + h) b₀) =
      (M.H (w₀ + 2 * h) b - M.H (w₀ + 2 * h) b₀) - (M.H (w₀ + h) b - M.H (w₀ + h) b₀) := by ring
    rw [e]; nlinarith
  have hu : |(M.H (w₀ - h) b - M.H (w₀ - 2 * h) b) / h -
      (M.H (w₀ - h) b₀ - M.H (w₀ - 2 * h) b₀) / h| ≤ ε / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    have := abs_sub (M.H (w₀ - h) b - M.H (w₀ - h) b₀) (M.H (w₀ - 2 * h) b - M.H (w₀ - 2 * h) b₀)
    have e : M.H (w₀ - h) b - M.H (w₀ - 2 * h) b - (M.H (w₀ - h) b₀ - M.H (w₀ - 2 * h) b₀) =
      (M.H (w₀ - h) b - M.H (w₀ - h) b₀) - (M.H (w₀ - 2 * h) b - M.H (w₀ - 2 * h) b₀) := by ring
    rw [e]; nlinarith
  rw [abs_le] at hl hu hc1 hc2 ⊢
  constructor <;> linarith [hl.1, hl.2, hu.1, hu.2, hc1.1, hc1.2, hc2.1, hc2.2]

-- (Internal helper, not a book item.)
lemma aux_r1_box {g : ℝ × ℝ → ℝ} {A : Set ℝ} {z a : ℝ}
    (hd : DifferentiableWithinAt ℝ g (univ ×ˢ A) (z, a)) (hA : A ∈ 𝓝 a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u b : ℝ, |u| < δ → |b - a| < δ →
      |g (z + u, b) - g (z, a) - (fderivWithin ℝ g (univ ×ˢ A) (z, a) (1, 0) * u +
        fderivWithin ℝ g (univ ×ˢ A) (z, a) (0, 1) * (b - a))| ≤ ε * max |u| |b - a| := by
  set L := fderivWithin ℝ g (univ ×ˢ A) (z, a)
  have h := hd.hasFDerivWithinAt.isLittleO.def hε
  have hN : 𝓝[univ ×ˢ A] (z, a) = 𝓝 (z, a) :=
    nhdsWithin_eq_nhds.2 (prod_mem_nhds univ_mem hA)
  rw [hN] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ, hδ, fun u b hu hb => ?_⟩
  have hdist : dist (z + u, b) (z, a) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
    exact max_lt hu hb
  have h1 := hball hdist
  have hv : ((z + u, b) - (z, a) : ℝ × ℝ) =
      u • ((1 : ℝ), (0 : ℝ)) + (b - a) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hL : L ((z + u, b) - (z, a)) = L (1, 0) * u + L (0, 1) * (b - a) := by
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hL] at h1
  have hn : ‖((z + u, b) - (z, a) : ℝ × ℝ)‖ = max |u| |b - a| := by
    rw [Prod.norm_def]; simp [Real.norm_eq_abs]
  rw [hn, Real.norm_eq_abs] at h1
  exact h1

-- (Internal helper, not a book item.)
lemma aux_r1_mixed_expansion (hconc : M.AgentRiskAverse) {z a : ℝ} (ha : a ∈ M.A)
    (hA : M.A ∈ 𝓝 a)
    (hd : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => deriv (fun w => M.H w q.2) q.1)
      (univ ×ˢ M.A) (z, a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u b, b ∈ M.A → |u| < δ → |b - a| < δ →
      |M.H (z + u) b - M.H z b - M.H (z + u) a + M.H z a -
        fderivWithin ℝ (fun q : ℝ × ℝ => deriv (fun w => M.H w q.2) q.1) (univ ×ˢ M.A) (z, a)
          (0, 1) * u * (b - a)| ≤ ε * |u| * (2 * |u| + |b - a|) := by
  set F : ℝ × ℝ → ℝ := fun q => deriv (fun w => M.H w q.2) q.1 with hF
  set L := fderivWithin ℝ F (univ ×ˢ M.A) (z, a) with hL
  obtain ⟨δ, hδ, hbox⟩ := aux_r1_box hd hA hε
  refine ⟨δ, hδ, fun u b hb hu hba => ?_⟩
  set φ : ℝ → ℝ := fun w => M.H w b - M.H w a - L (0, 1) * (b - a) * (w - z) with hφ
  set φ' : ℝ → ℝ := fun w => deriv (fun w => M.H w b) w - deriv (fun w => M.H w a) w -
    L (0, 1) * (b - a) with hφ'
  have hder : ∀ w, HasDerivAt φ (φ' w) w := fun w => by
    have h1 := ((hconc b hb).1 w).hasDerivAt
    have h2 := ((hconc a ha).1 w).hasDerivAt
    have h3 := ((hasDerivAt_id w).sub_const z).const_mul (L (0, 1) * (b - a))
    have h3' : HasDerivAt (fun y => L (0, 1) * (b - a) * (y - z)) (L (0, 1) * (b - a)) w := by
      simpa using h3
    exact (h1.sub h2).sub h3'
  have hbd : ∀ w ∈ uIcc z (z + u), ‖φ' w‖ ≤ ε * (2 * |u| + |b - a|) := by
    intro w hw
    have hv : |w - z| ≤ |u| := by
      have := abs_sub_left_of_mem_uIcc hw
      simpa [abs_sub_comm, add_sub_cancel_left] using this
    have hv' : |w - z| < δ := hv.trans_lt hu
    have e1 := hbox (w - z) b hv' hba
    have e2 := hbox (w - z) a hv' (by simpa using hδ)
    simp only [sub_self, mul_zero, add_zero, abs_zero, add_sub_cancel] at e1 e2
    have hmax : max |w - z| 0 = |w - z| := max_eq_left (abs_nonneg _)
    rw [hmax] at e2
    have hm : max |w - z| |b - a| ≤ |u| + |b - a| :=
      max_le (by linarith [abs_nonneg (b - a)]) (by linarith [abs_nonneg u])
    rw [Real.norm_eq_abs]
    have hφw : φ' w = (F (w, b) - F (z, a) - (L (1, 0) * (w - z) + L (0, 1) * (b - a))) -
        (F (w, a) - F (z, a) - L (1, 0) * (w - z)) := by
      simp only [hφ', hF]; ring
    rw [hφw]
    have := abs_sub (F (w, b) - F (z, a) - (L (1, 0) * (w - z) + L (0, 1) * (b - a)))
      (F (w, a) - F (z, a) - L (1, 0) * (w - z))
    have hε' : ε * max |w - z| |b - a| ≤ ε * (|u| + |b - a|) := mul_le_mul_of_nonneg_left hm hε.le
    have hε'' : ε * |w - z| ≤ ε * |u| := mul_le_mul_of_nonneg_left hv hε.le
    nlinarith
  have hmvt := (convex_uIcc z (z + u)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (hder w).hasDerivWithinAt) hbd left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  have e : φ (z + u) - φ z = M.H (z + u) b - M.H z b - M.H (z + u) a + M.H z a -
      L (0, 1) * u * (b - a) := by simp only [hφ]; ring
  rw [e] at hmvt
  calc _ ≤ ε * (2 * |u| + |b - a|) * |u| := hmvt
    _ = ε * |u| * (2 * |u| + |b - a|) := by ring

-- (Internal helper, not a book item.)
lemma aux_r1_deriv_continuousWithinAt (hconc : M.AgentRiskAverse) (hH2 : M.MarginalDisutilityPos)
    {w₀ b₀ : ℝ} (hb₀ : b₀ ∈ M.A) :
    ContinuousWithinAt (fun q : ℝ × ℝ => deriv (fun w => M.H w q.2) q.1) (univ ×ˢ M.A)
      (w₀, b₀) := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨h, hh, hev⟩ := M.aux_r1_deriv_near hconc hH2 hb₀ w₀ (ε := ε / 2) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨min h δ, lt_min hh hδ, fun {q} hq hdist => ?_⟩
  have hq2 : q.2 ∈ M.A := (mem_prod.1 hq).2
  rw [Prod.dist_eq] at hdist
  have h1 : dist q.1 w₀ < h := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have h2 : dist q.2 b₀ < δ := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have := hball ⟨Metric.mem_ball.2 h2, hq2⟩ hq2 q.1 (by rwa [Real.dist_eq] at h1)
  rw [Real.dist_eq]
  linarith

-- (Internal helper, not a book item.)
lemma aux_r1_deriv_bounded (hconc : M.AgentRiskAverse) (hH2 : M.MarginalDisutilityPos)
    {K : Set ℝ} (hK : IsCompact K) (hKA : K ⊆ M.A) (m : ℝ) :
    ∃ L, ∀ w ∈ Icc (-m) m, ∀ b ∈ K, |deriv (fun w => M.H w b) w| ≤ L := by
  have hc : IsCompact (Icc (-m) m ×ˢ K) := isCompact_Icc.prod hK
  have hcont : ContinuousOn (fun q : ℝ × ℝ => deriv (fun w => M.H w q.2) q.1)
      (Icc (-m) m ×ˢ K) := fun q hq =>
    (M.aux_r1_deriv_continuousWithinAt hconc hH2 (w₀ := q.1) (hKA (mem_prod.1 hq).2)).mono
      (prod_mono (subset_univ _) hKA)
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuousOn hcont
  exact ⟨L, fun w hw b hb => by simpa [Real.norm_eq_abs] using hL (w, b) ⟨hw, hb⟩⟩

end GeneralSignalModel

end Papers.Holmstrom1979
