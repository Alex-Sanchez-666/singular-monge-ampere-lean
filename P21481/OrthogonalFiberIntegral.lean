import P21481.OrthogonalFiberNorm
import P21481.FiberDilationIntegral
import P21481.FiberPowerCancel
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem orthogonal_fiber_integral (V : Submodule ℝ E) (κ : Measure Vᗮ) [κ.IsAddHaarMeasure]
    (e : V) (he : ‖e‖ = 1) (v : V) (hv : v ≠ 0) :
    ∫⁻ w : Vᗮ, ENNReal.ofReal (‖(v:E)+(w:E)‖ ^ (1-(Module.finrank ℝ E : ℝ))) ∂κ =
      ENNReal.ofReal (‖v‖ ^ (1-(Module.finrank ℝ V : ℝ))) *
        ∫⁻ w : Vᗮ, ENNReal.ofReal (‖(e:E)+(w:E)‖ ^ (1-(Module.finrank ℝ E : ℝ))) ∂κ := by
  let t := 1-(Module.finrank ℝ E : ℝ)
  let f := fun (x : V) (w : Vᗮ) => ENNReal.ofReal (‖(x:E)+(w:E)‖ ^ t)
  have hf (x : V) : Measurable (f x) :=
    ((measurable_const.add measurable_subtype_coe).norm.pow_const t).ennreal_ofReal
  have hp := norm_pos_iff.mpr hv
  have heq (w : Vᗮ) : f v (‖v‖ • w) = ENNReal.ofReal (‖v‖ ^ t) * f e w := by
    unfold f
    change ENNReal.ofReal (‖(v:E) + ‖v‖ • (w:E)‖ ^ t) = _
    rw [orthogonal_fiber_norm V e he,
      Real.mul_rpow hp.le (norm_nonneg _),ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _)]
  change (∫⁻ w, f v w ∂κ) = _ * ∫⁻ w, f e w ∂κ
  rw [fiber_dilation_integral κ _ (hf v) hp]
  simp_rw [heq]
  rw [lintegral_const_mul _ (hf e),← mul_assoc]
  exact congrArg (fun z => z * ∫⁻ w, f e w ∂κ)
    (fiber_power_cancel V.finrank_add_finrank_orthogonal hp)
end P21481
