import P21481.HeightAntitoneOfMoment
import P21481.HeightRatioOfStationary
import Mathlib.Analysis.Calculus.MeanValue
import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem height_secant_bracket {H : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioi 0) H)
    {s t β : ℝ} (hs : 0 < s) (hst : s < t)
    (h1 : derivWithin H (Ioi s) s = β * H s / s)
    (h2 : derivWithin H (Ioi t) t = β * H t / t) :
    β * H t / t ≤ (H t - H s) / (t-s) ∧ (H t - H s) / (t-s) ≤ β * H s / s := by
  have ht := hs.trans hst
  rw [← h1,← h2]
  constructor
  · apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp
      (concave_right_derivative hc ht))
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [slope_def_field]
    exact hc.slope_anti_adjacent hs (ht.trans hw) hst hw
  simpa only [slope_def_field] using hc.slope_le_of_hasDerivWithinAt_Ioi hs ht hst
    (concave_right_derivative hc hs)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem support_deriv_of_ratio {B : ℝ → NonemptyCompacts E} {β v : ℝ} {θ : E}
    (hv : 0 < v) (hr : 0 < (supportRadius B v θ).toReal)
    (he : heightRatio B β v θ = 1) :
    derivWithin (fun t => bodyGain (B t) θ 0) (Ioi v) v = β * bodyGain (B v) θ 0 / v := by
  let d := derivWithin (fun t => bodyGain (B t) θ 0) (Ioi v) v
  have hd : 0 < d := by
    by_contra! hn
    change 0 < ((ENNReal.ofReal d)⁻¹).toReal at hr
    simp [ENNReal.ofReal_eq_zero.mpr hn] at hr
  change β * bodyGain (B v) θ 0 * ((ENNReal.ofReal d)⁻¹).toReal / v = 1 at he
  rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal hd.le] at he
  field_simp at he
  change d = _
  rw [eq_div_iff hv.ne']
  linarith

end P21481
