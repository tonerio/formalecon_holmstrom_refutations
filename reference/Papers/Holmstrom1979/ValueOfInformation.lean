-- Modified source slice of FormalEcon 0747db1a64949b3b1d744fa76eb46898fca7d518 (Apache-2.0).
-- Selected statements below are propositions, not assumed theorems.
/-
Holmström (1979), §5 "Value of information": *Proposition 3.*

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §4, printed p. 82; §5, printed pp. 83–84; *Proposition 3.*, printed
p. 84; *Proof:*, printed pp. 85–86. Full reference: `papers/README.md`.

Faithfulness records: entries `H79-P3` and `H79-P3-fin` in
`ledger/paper-reference/Holmstrom1979.md`, each paired with the declaration-free record
`H79-P3-book` in the same file.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.ClusterPt
import Papers.Holmstrom1979.CertaintyEquivalentRule
import Papers.Holmstrom1979.InformativeSignalDominance
import Papers.Holmstrom1979.Informativeness
import Papers.Holmstrom1979.SignalModel
import Papers.Holmstrom1979.ValueOfInformationNecessity
import Papers.Holmstrom1979.ValueOfInformationSufficiency
import Rubinstein.Lecture03.Satisficing

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] (M : SignalModel Y)

def valuable_iff_informative_asProp : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (M : SignalModel Y)
    (_hM : M.Standing) (_hV : M.MarginalDisutilityPos)
    (_hFa : M.FaNonpos) (_hFa' : M.FaNegSomewhere) (_h21 : M.InFootnote21Class)
    (s : ℝ → ℝ) (a : ℝ) (_hsb : M.IsSecondBest s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (_hinterior : a ∈ interior M.A) (_hband : M.StrictlyInsideBand s)
    (_hG : M.PrincipalMarginalUtilityPos) (_hA : IsPreconnected M.A)
    (_hU : M.AgentMarginalUtilityNonneg) (_hsep : M.AgentChoiceWellSeparated s a)
    (_hquad : M.AgentChoiceQuadraticGrowth s a)
    (_hquadlb : M.AgentChoiceQuadraticLowerBound s a) (_hreg : M.DiffUnderIntegralAt s a)
    (_hzf : M.ZeroFreeAlongActions),
    (∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) ↔
      IsInformative M.A M.ν M.f

end SignalModel
end Papers.Holmstrom1979
