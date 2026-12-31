import P21481.DistanceExtensionConvex
import P21481.CompactWeightBounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem compact_distance_convex {A : Set E} (ha : IsCompact A) (hc : Convex ℝ A)
    (hn : A.Nonempty) : ConvexOn ℝ univ (fun x => infDist x A) := by
  have he : distanceExtension A (fun _ => 0) 1 = fun x => infDist x A := by
    funext x
    obtain ⟨y,hy,he,hl⟩ := distanceExtension_attains ha hn
      (continuousOn_const (c := (0:ℝ))) 1 x
    obtain ⟨z,hz,hz'⟩ := ha.exists_infDist_eq_dist hn x
    refine le_antisymm ?_ ?_
    · rw [hz']
      simpa using hl z hz
    rw [he,zero_add,one_mul]
    exact infDist_le_dist_of_mem hy
  rw [← he]
  exact distanceExtension_convex ha hn continuousOn_const
    (convexOn_const _ hc) zero_le_one

end P21481
