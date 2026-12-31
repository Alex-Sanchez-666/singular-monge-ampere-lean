import P21481.ProjectionRigidityOfMoment
import P21481.RayCutMoment
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem support_increment_ray (B : ℝ → NonemptyCompacts E) (θ : E)
    (hc : ConcaveOn ℝ (Ioi 0) (fun t => bodyGain (B t) θ 0))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (hf : supportRadius B s θ ≠ ∞) :
    ENNReal.ofReal (bodyGain (B t) θ 0 - bodyGain (B s) θ 0) *
      (supportRadius B s θ ^ 2 / 2) ≤ ENNReal.ofReal ((t-s)/2) * supportRadius B s θ := by
  let H := fun w => bodyGain (B w) θ 0
  let d := derivWithin H (Ioi s) s
  have hd : 0 < d := ENNReal.ofReal_pos.mp (pos_of_ne_zero (ENNReal.inv_ne_top.mp hf))
  have hle : H t - H s ≤ d * (t-s) := by
    have h := hc.slope_le_of_hasDerivWithinAt_Ioi hs (hs.trans hst) hst
      (concave_right_derivative hc hs)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hst)] at h
    exact h
  refine le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le) ?_
  change ENNReal.ofReal (d * (t-s)) * ((ENNReal.ofReal d)⁻¹ ^ 2 / 2) ≤
    ENNReal.ofReal ((t-s)/2) * (ENNReal.ofReal d)⁻¹
  rw [ENNReal.ofReal_mul hd.le,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
    ENNReal.ofReal_ofNat,sq,div_eq_mul_inv,div_eq_mul_inv]
  have he := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top
  apply le_of_eq
  calc
    _ = ENNReal.ofReal d * (ENNReal.ofReal d)⁻¹ *
        (ENNReal.ofReal (t-s) * (2:ℝ≥0∞)⁻¹ * (ENNReal.ofReal d)⁻¹) := by ac_rfl
    _ = _ := by rw [he,one_mul]

end P21481
