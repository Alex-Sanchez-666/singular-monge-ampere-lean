import P21481.PositiveFamily
import P21481.ProjectedPlateauRound
import P21481.RoundViewScale
import P21481.ProjectedEquation
import P21481.DyadicRoundSections
import P21481.PlateauScale
import P21481.ScalarRoundLimit
import P21481.ScalarPlateauLimits
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

/-- Compact representative of a Euclidean ball, with a harmless convention
for negative radii. Only positive radii enter the plateau statement. -/
noncomputable def compactRound (E : Type*) [NormedAddCommGroup E] [ProperSpace E]
    (r : ℝ) : NonemptyCompacts E :=
  ⟨⟨closedBall 0 (max 0 r),isCompact_closedBall _ _⟩,⟨0,mem_closedBall_self (le_max_left _ _)⟩⟩

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem compactRound_coe {r : ℝ} (hr : 0 < r) :
    (compactRound E r : Set E) = closedBall 0 r := by
  change closedBall 0 (max 0 r) = _
  rw [max_eq_right hr.le]

noncomputable def scaledBody (K : NonemptyCompacts E) (s : ℝ) : NonemptyCompacts E :=
  bodyImage (s • ContinuousLinearMap.id ℝ E) K

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem scaledBody_coe (K : NonemptyCompacts E) (s : ℝ) :
    (scaledBody K s : Set E) = s • (K:Set E) := rfl

end P21481
