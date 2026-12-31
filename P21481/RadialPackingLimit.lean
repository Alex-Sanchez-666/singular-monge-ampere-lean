import P21481.PatchLower
import P21481.RadialBounds
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]
open scoped ENNReal

theorem radial_packing_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    {e a : E} {S : Set E} {c C b B : ℝ} {d : ℝ≥0∞} {N : ℕ}
    (hd : 0 < d) (hd' : d ≠ ∞) (hc : 0 < c) (hC : 0 < C) (hb : 0 < b) (hB : 0 < B)
    (hp : 0 < μ.real S) (ht : μ S ≠ ∞)
    (hl : ENNReal.ofReal c * μ (innerCopy e a S) ≤ singularRadialMeasure μ (innerCopy e a S))
    (hu : singularRadialMeasure μ S ≤ ENNReal.ofReal C * μ S)
    (h : N * (ENNReal.ofReal b * (d * singularRadialMeasure μ (innerCopy e a S))) ≤
      ENNReal.ofReal B * (d * singularRadialMeasure μ S)) :
    (N:ℝ) * (b * c * (1/2:ℝ)^Module.finrank ℝ E) ≤ B * C := by
  have hi := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl hd.le) (show 0 ≤ ENNReal.ofReal b from zero_le))
    (show 0 ≤ (N:ℝ≥0∞) from zero_le)).trans (h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu hd.le) zero_le))
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hd' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht))) hi
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal hC.le,ENNReal.toReal_ofReal hb.le,ENNReal.toReal_ofReal hB.le,
    ← measureReal_def,innerCopy_mass] at hr
  apply le_of_mul_le_mul_right _ (mul_pos (ENNReal.toReal_pos hd.ne' hd') hp)
  convert hr using 1 <;> ring

end P21481
