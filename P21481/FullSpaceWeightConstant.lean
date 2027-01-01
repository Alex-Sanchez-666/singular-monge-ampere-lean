import P21481.WeightNondecreasingRay
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped ENNReal

omit [FiniteDimensional ℝ E] in
theorem full_space_weight_constant {w : E → ℝ≥0∞} {α : ℝ} (ha : 0 < α)
    (hw : ConcaveOn ℝ univ (fun z => (w z).toReal ^ α)) (hf : ∀ z, w z ≠ ∞) :
    ∀ z, w z = w 0 := by
  have h (x y : E) : w x ≤ w y := by
    simpa using weight_nondecreasing_ray ha hw (fun z _ => hf z) (mem_univ x)
      (v:=y-x) (fun _ _ => mem_univ _)
  exact fun z => le_antisymm (h z 0) (h 0 z)

end P21481
