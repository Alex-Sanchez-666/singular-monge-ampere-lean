import P21481.SchauderKernelFamily
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {a K c r : ℝ} {B : E →L[ℝ] E}

theorem schScaled_integral {F : E → ℝ} (hF : Continuous F) (x : E) (hr : 0 < r)
    {P : ℝ} (hb : ∀ v : E, ‖v‖ ≤ 2 → F (x+r • v) ≤ P)
    (hz : ∀ v : E, 2 < ‖v‖ → F (x+r • v) = 0) :
    (∫ w, F w ∂μ) ≤ r ^ Module.finrank ℝ E * (μ.real (closedBall (0:E) 2) * P) := by
  let G := fun v : E => F (x+r • v)
  have he : (∫ w, F w ∂μ) = r ^ Module.finrank ℝ E * ∫ v, G v ∂μ := by
    rw [← integral_add_left_eq_self x (μ:=μ) (f:=F),
      ← smul_eq_mul,← Measure.integral_comp_inv_smul_of_nonneg μ G hr.le]
    simp only [G,smul_inv_smul₀ hr.ne']
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
  have hzero : ∀ v ∉ closedBall (0:E) 2, G v = 0 := by
    intro v hv
    apply hz
    simpa only [mem_closedBall,dist_zero_right,not_le] using hv
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← smul_eq_mul,← setIntegral_const]
  have hG : Continuous G := hF.comp (continuous_const.add (continuous_const.smul continuous_id))
  exact setIntegral_mono_on (hG.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall
    (fun v hv => hb v (by simpa using mem_closedBall.mp hv))

end P21481
