import P21481.DistanceExtension
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

theorem distanceExtension_lipschitz {A : Set E} (ha : IsCompact A) (hn : A.Nonempty)
    {f : E → ℝ} {L : NNReal} (hf : LipschitzOnWith L f A) :
    LipschitzWith L (distanceExtension A f L) ∧ EqOn (distanceExtension A f L) f A := by
  have hh := distanceExtension_attains ha hn hf.continuousOn (L:ℝ)
  have h (x y : E) : distanceExtension A f L x - distanceExtension A f L y ≤ (L:ℝ) * dist x y := by
    obtain ⟨z,hz,he,_⟩ := hh y
    obtain ⟨_,_,_,hl⟩ := hh x
    linarith only [he,hl z hz,mul_le_mul_of_nonneg_left (dist_triangle x y z) L.coe_nonneg]
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,abs_sub_le_iff]
    exact ⟨h x y,by rw [dist_comm x y]; exact h y x⟩
  · intro x hx
    obtain ⟨y,hy,he,hl⟩ := hh x
    refine le_antisymm (by simpa using hl x hx) ?_
    have hs := hf.dist_le_mul x hx y hy
    rw [Real.dist_eq] at hs
    linarith only [he,(le_abs_self _).trans hs]

end P21481
