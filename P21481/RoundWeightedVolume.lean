import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise
variable [MeasurableSpace E] [BorelSpace E]

theorem round_weighted_volume (μ : Measure E) [μ.IsAddHaarMeasure]
    {c : ℝ≥0∞} (hc : 0 < c) (hf : c ≠ ∞)
    (V : ℝ → ℝ≥0∞) (hv : ∀ v > 0, V v =
      c * μ (closedBall 0 ((1/2) * v^((Module.finrank ℝ E:ℝ)+1)⁻¹))) :
    ∀ v > 0, (V v).toReal / (V 1).toReal =
      v^((Module.finrank ℝ E:ℝ)/((Module.finrank ℝ E:ℝ)+1)) := by
  intro v h
  let a := ((Module.finrank ℝ E:ℝ)+1)⁻¹
  have hp : 0 < v^a := Real.rpow_pos_of_pos h _
  have he : closedBall (0:E) ((1/2)*v^a) = v^a • closedBall (0:E) (1/2) := by
    rw [_root_.smul_closedBall _ _ (by norm_num),smul_zero,Real.norm_of_nonneg hp.le,mul_comm]
  have hm : 0 < (μ (closedBall (0:E) (1/2))).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ (by norm_num)).ne' (isCompact_closedBall _ _).measure_lt_top.ne
  have hp' := ENNReal.toReal_pos hc.ne' hf
  rw [hv _ h,hv _ one_pos,Real.one_rpow,mul_one,he,μ.addHaar_smul_of_nonneg hp.le,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hp.le _)]
  have hh : (v^a)^Module.finrank ℝ E =
      v^((Module.finrank ℝ E:ℝ)/((Module.finrank ℝ E:ℝ)+1)) := by
    rw [← Real.rpow_mul_natCast h.le,div_eq_mul_inv,mul_comm a]
  rw [hh]
  field_simp

end P21481
