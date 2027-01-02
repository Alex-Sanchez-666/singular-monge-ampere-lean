import P21481.MedianRelativeLimit
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem oscillation_zoom {X : Set E} {p : E → ℝ} (ho : IsOpen X)
    (hz : ∀ y ∉ X, p y = 0) {m : E} {b r T R : ℝ}
    (hr : 0 < r) (ht : 0 < T) (hR : R ≤ T)
    (hi : IntegrableOn (fun y => |p y-b|) (X ∩ ball m r) μ)
    (he : medianMeanError μ X p m b r < 1 / (T^Module.finrank ℝ E*T)) :
    (∫ x in ball (0:E) R, ‖p (m+(r/T) • x)-X.indicator (fun _ => b) (m+(r/T) • x)‖ ∂μ) ≤
      (1/T)*μ.real (ball (0:E) 1) := by
  let g := fun y => ‖p y-X.indicator (fun _ => b) y‖
  have hg : g = X.indicator (fun y => |p y-b|) := by
    funext y
    by_cases hy : y ∈ X
    · simp [g,hy,Real.norm_eq_abs]
    simp [g,hy,hz y hy]
  have hsub : r/T*R ≤ r := (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ r/T)).trans_eq
    (div_mul_cancel₀ _ ht.ne')
  have hm : (∫ y in ball m (r/T*R), g y ∂μ) ≤ ∫ y in ball m r, g y ∂μ := by
    rw [hg,setIntegral_indicator ho.measurableSet,setIntegral_indicator ho.measurableSet,
      inter_comm _ X,inter_comm (ball m r) X]
    apply setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
    exact Eventually.of_forall fun _ h => ⟨h.1,ball_subset_ball hsub h.2⟩
  rw [median_ball_change μ m g (div_pos hr ht)]
  have hv := hm.trans (median_mass_error (μ:=μ) ho hz m b hr)
  have hw := hv.trans (mul_le_mul_of_nonneg_right he.le
    (mul_nonneg (pow_nonneg hr.le _) measureReal_nonneg))
  apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ ((r/T)^Module.finrank ℝ E)⁻¹)).trans_eq
  rw [div_pow]
  field_simp
end P21481
