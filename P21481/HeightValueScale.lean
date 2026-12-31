import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem heightValue_scale {t V v : ℝ} (ht : 0 < t) (hV : 0 < V) (hv : 0 < v)
    (β γ : ℝ) (I P : ℝ≥0∞) :
    heightValue β γ (t*v) (ENNReal.ofReal t * (ENNReal.ofReal V * I))
      (ENNReal.ofReal V * P) / (V / t ^ γ) = heightValue β γ v I P := by
  unfold heightValue
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.le,ENNReal.toReal_ofReal hV.le,
    Real.mul_rpow ht.le hv.le]
  have htp := Real.rpow_pos_of_pos ht γ
  have hvp := Real.rpow_pos_of_pos hv γ
  by_cases hβ : β = 0
  · simp [hβ]
    field_simp
  field_simp

end P21481
