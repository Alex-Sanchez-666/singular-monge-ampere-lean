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

theorem convex_local_extension (ha : IsCompact A) (hc : Convex ℝ A) (hn : A.Nonempty)
    (ho : IsOpen D) (hs : A ⊆ D) {V : E → ℝ} (hv : ConvexOn ℝ D V) :
    ∃ (F : E → ℝ) (L : NNReal), ConvexOn ℝ univ F ∧ LipschitzWith L F ∧
      ∀ x ∈ interior A, F =ᶠ[𝓝 x] V := by
  obtain ⟨L,hL⟩ := ((hv.locallyLipschitzOn ho).mono hs).exists_lipschitzOnWith_of_compact ha
  obtain ⟨hl,he⟩ := distanceExtension_lipschitz ha hn hL
  refine ⟨_,L,distanceExtension_convex ha hn hL.continuousOn (hv.subset hs hc)
    L.coe_nonneg,hl,?_⟩
  intro x hx
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact he hy

end P21481
