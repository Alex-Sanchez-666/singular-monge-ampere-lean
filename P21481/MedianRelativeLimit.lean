import P21481.MedianMassError
import P21481.MedianBallChange
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [Nontrivial E] in
theorem median_relative_limit {X : Set E} {p : E → ℝ} (ho : IsOpen X)
    (hz : ∀ y ∉ X, p y = 0) {m : E} {b : ℝ}
    (hv : RelativeLebesgueValue μ X p m b) {R : ℝ} (hr : 0 < R) :
    Tendsto (fun s : ℝ => ∫ x in ball (0:E) R,
      ‖p (m+s • x)-X.indicator (fun _ => b) (m+s • x)‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => s*R) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const R
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_pos hs hr
  unfold RelativeLebesgueValue at hv
  have hu := (hv.comp ht).mul_const (R^Module.finrank ℝ E * μ.real (ball 0 1))
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun s => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  rw [median_ball_change μ m (fun y => ‖p y-X.indicator (fun _ => b) y‖) hp]
  refine (mul_le_mul_of_nonneg_left (median_mass_error (μ:=μ) ho hz m b (mul_pos hp hr))
    (by positivity : 0 ≤ (s^Module.finrank ℝ E)⁻¹)).trans_eq ?_
  rw [Function.comp_apply,mul_pow]
  field_simp
end P21481
