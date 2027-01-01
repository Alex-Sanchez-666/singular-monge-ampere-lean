import P21481.CylinderLimitSplit
import P21481.ProjectedMass
import P21481.ProjectedCylinder
import P21481.ProjectedLIntegral
import P21481.CompactTestBound
import P21481.AxisStretch
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem cylinder_exponents (k : ℕ) {t : ℝ} (ht : 0 < t) :
    let r := t^((1:ℝ)/((k:ℝ)+1))
    0 < r ∧ t/r = t^((k:ℝ)/(k+1)) ∧ t/r = r^k := by
  intro r
  have he : t/r = t^((k:ℝ)/(k+1)) := by
    unfold r
    rw [show (k:ℝ)/(k+1) = 1-1/((k:ℝ)+1) by field_simp; ring,
      Real.rpow_sub ht,Real.rpow_one]
  refine ⟨by unfold r; positivity,he,?_⟩
  rw [he]
  unfold r
  rw [← Real.rpow_mul_natCast ht.le,show 1/((k:ℝ)+1)*k = (k:ℝ)/(k+1) by ring]

end P21481
