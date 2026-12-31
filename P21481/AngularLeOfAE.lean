import P21481.HeightAntitoneOfMoment
import P21481.HeightRatioOfStationary
import Mathlib.Analysis.Calculus.MeanValue
import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem angular_le_of_ae {W : Submodule ℝ E} {ρ α : Measure E}
    (h : AngularRepresentation W ρ α) {f g : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) (he : f ≤ᵐ[α] g)
    {θ : E} (hw : θ ∈ W) (hn : ‖θ‖ = 1) : f θ ≤ g θ := by
  by_contra! ht
  have hp := (h.2.2.1 {x | g x < f x} (isOpen_lt hg hf)).2 ⟨θ,ht,hw,hn⟩
  change ∀ᵐ x ∂α, f x ≤ g x at he
  rw [ae_iff] at he
  exact hp.ne' (by simpa only [not_le] using he)

end P21481
