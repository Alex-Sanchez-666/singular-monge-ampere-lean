import P21481.MeanDifferential
open MeasureTheory Set Metric
namespace P21481
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem mean_differential_lower {F : X → ℝ} (hf : ContDiff ℝ 1 F) (A B V : X) (c : ℝ)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, c ≤ fderiv ℝ F (A + t • (B-A)) V) :
    c ≤ meanDifferential F A B V := by
  let G := fun t : ℝ => fderiv ℝ F (A + t • (B-A))
  have hc : Continuous G := (hf.continuous_fderiv one_ne_zero).comp
    (by fun_prop : Continuous (fun t : ℝ => A + t • (B-A)))
  change c ≤ (∫ t in Ioc (0:ℝ) 1, G t) V
  rw [ContinuousLinearMap.integral_apply (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  have hi : IntegrableOn (fun t => G t V) (Ioc (0:ℝ) 1) :=
    (hc.clm_apply continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he := setIntegral_mono_on (integrableOn_const (C := c) (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤))
    hi measurableSet_Ioc h
  simpa [Real.volume_real_Ioc] using he

end P21481
