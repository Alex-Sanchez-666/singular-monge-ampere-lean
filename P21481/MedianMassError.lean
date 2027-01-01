import P21481.MedianErrorBound
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

noncomputable def medianMeanError (μ : Measure E) (X : Set E) (p : E → ℝ)
    (m : E) (b r : ℝ) : ℝ :=
  (∫ y in X ∩ ball m r, |p y-b| ∂μ) / μ.real (X ∩ ball m r)

def RelativeLebesgueValue (μ : Measure E) (X : Set E) (p : E → ℝ)
    (m : E) (b : ℝ) : Prop :=
  Tendsto (medianMeanError μ X p m b) (𝓝[>] 0) (𝓝 0)

omit [Nontrivial E] in
theorem median_mass_error {X : Set E} {p : E → ℝ} (ho : IsOpen X)
    (hz : ∀ y ∉ X, p y = 0) (m : E) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y in ball m r, ‖p y-X.indicator (fun _ => b) y‖ ∂μ) ≤
      medianMeanError μ X p m b r * (r^Module.finrank ℝ E * μ.real (ball 0 1)) := by
  have he : (fun y => ‖p y-X.indicator (fun _ => b) y‖) =
      X.indicator (fun y => |p y-b|) := by
    funext y
    by_cases hy : y ∈ X
    · simp [hy,Real.norm_eq_abs]
    simp [hy,hz y hy]
  rw [he,setIntegral_indicator ho.measurableSet,inter_comm]
  have hv : μ.real (X ∩ ball m r) ≤ r^Module.finrank ℝ E * μ.real (ball 0 1) := by
    have hh := measureReal_mono (μ:=μ) (show X ∩ ball m r ⊆ ball m r from inter_subset_right) measure_ball_ne_top
    rw [measureReal_def,measureReal_def,μ.addHaar_ball_of_pos _ hr,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh
  unfold medianMeanError
  by_cases hn : μ.real (X ∩ ball m r) = 0
  · have h0 := (measureReal_eq_zero_iff (ne_top_of_le_ne_top measure_ball_ne_top
      (measure_mono (show X ∩ ball m r ⊆ ball m r from inter_subset_right)))).mp hn
    rw [Measure.restrict_eq_zero.mpr h0]
    simp
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (div_nonneg
    (integral_nonneg fun _ => abs_nonneg _) measureReal_nonneg))
  rw [div_mul_cancel₀ _ hn]
end P21481
