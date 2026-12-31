import P21481.LimitFunctionalAC
import P21481.ConcaveRightDerivative
import P21481.LimitSupportConcave
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem support_radius_product (B : ℝ → NonemptyCompacts E) (θ : E)
    (hc : ConcaveOn ℝ (Ioi 0) (fun t => bodyGain (B t) θ 0))
    {v : ℝ} (hv : 0 < v)
    (hs : ∀ t > v, v * bodyGain (B t) θ 0 ≤ t * bodyGain (B v) θ 0)
    (hf : supportRadius B v θ ≠ ∞) :
    0 < (supportRadius B v θ).toReal ∧
    v ≤ bodyGain (B v) θ 0 * (supportRadius B v θ).toReal := by
  let H := fun t => bodyGain (B t) θ 0
  let d := derivWithin H (Ioi v) v
  have hd : 0 < d := ENNReal.ofReal_pos.mp (pos_of_ne_zero (ENNReal.inv_ne_top.mp hf))
  have hle : d ≤ H v / v := by
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show v ∉ Ioi v by simp)).mp
      (concave_right_derivative hc hv))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : v < t := ht
    rw [slope_def_field,div_le_div_iff₀ (sub_pos.mpr ht') hv]
    unfold H
    linarith [hs t ht']
  change 0 < ((ENNReal.ofReal d)⁻¹).toReal ∧ v ≤ H v * ((ENNReal.ofReal d)⁻¹).toReal
  rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal hd.le,← div_eq_mul_inv]
  exact ⟨inv_pos.mpr hd,(le_div_iff₀ hd).mpr (by linarith [(le_div_iff₀ hv).mp hle])⟩

end P21481
