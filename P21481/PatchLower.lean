import P21481.InnerCopy
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem innerCopy_mass (e a : E) (S : Set E) :
    μ.real (innerCopy e a S) = (1/2:ℝ) ^ Module.finrank ℝ E * μ.real S := by
  rw [measureReal_def,innerCopy,measure_preimage_add_right,
    μ.addHaar_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),measureReal_def]

theorem patch_mass_lower {D S : Set E} {w : E → ℝ} {e a : E} {H c : ℝ}
    (hc : Convex ℝ S) (hd : S ⊆ D) (he : e ∈ S) (ha : a ∈ S)
    (hw : ∀ x ∈ S, -2*H ≤ w x ∧ w x ≤ 0)
    (ht : μ (polarPatch S e a H) ≠ ⊤)
    (hl : c * μ.real (innerCopy e a S) ≤ μ.real (slopeImage D w (innerCopy e a S))) :
    ((1/32:ℝ) ^ Module.finrank ℝ E * c * (1/2:ℝ) ^ Module.finrank ℝ E) *
      μ.real S ≤ μ.real (polarPatch S e a H) := by
  have hm := measureReal_mono (μ:=μ) (innerCopy_slopes hc hd he ha hw) ht
  rw [measureReal_def,μ.addHaar_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/32),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hm
  rw [innerCopy_mass] at hl
  rw [mul_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans hm
end P21481
