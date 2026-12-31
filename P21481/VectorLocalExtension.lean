import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import P21481.DistanceExtensionLipschitz
import P21481.DistanceExtensionConvex
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {A D : Set E}

theorem vector_local_extension (ha : IsCompact A) (hs : A ⊆ D)
    {Z : E → E} (hz : LocallyLipschitzOn D Z) :
    ∃ (G : E → E) (L : NNReal), LipschitzWith L G ∧
      ∀ x ∈ interior A, G =ᶠ[𝓝 x] Z := by
  obtain ⟨L,hL⟩ := (hz.mono hs).exists_lipschitzOnWith_of_compact ha
  obtain ⟨G,hG,he⟩ := hL.extend_finite_dimension
  refine ⟨G,_,hG,?_⟩
  intro x hx
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact (he hy).symm

end P21481
