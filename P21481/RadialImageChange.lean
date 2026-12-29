import Mathlib.MeasureTheory.Function.Jacobian
import P21481.Transport
open MeasureTheory
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {J : E → E →L[ℝ] E}

noncomputable def inverseDensity (μ : Measure E) (F : E → E)
    (J : E → E →L[ℝ] E) (y : E) : ℝ :=
  |(J y).det| * (((Module.finrank ℝ E : ℝ) * μ.real (ball (0:E) 1))⁻¹ *
    ‖F y‖ ^ (1 - (Module.finrank ℝ E : ℝ)))

theorem radial_image_change (hX : MeasurableSet X)
    (hJ : ∀ y ∈ X, HasFDerivAt F (J y) y) (hi : InjOn F X)
    {A : Set E} (hA : MeasurableSet A) :
    singularRadialMeasure μ (F '' (X ∩ A)) =
      (μ.restrict X).withDensity (fun y => ENNReal.ofReal (inverseDensity μ F J y)) A := by
  have hm := hX.inter hA
  have hd : ∀ y ∈ X ∩ A, HasFDerivWithinAt F (J y) (X ∩ A) y :=
    fun y hy => (hJ y hy.1).hasFDerivWithinAt
  have hin := hi.mono (show X ∩ A ⊆ X from inter_subset_left)
  rw [singularRadialMeasure,withDensity_apply _ (measurable_image_of_fderivWithin hm hd hin),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hm hd hin,withDensity_apply _ hA,
    Measure.restrict_restrict hA,inter_comm A X]
  simp only [inverseDensity,ENNReal.ofReal_mul (abs_nonneg _)]
end P21481
