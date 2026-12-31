import P21481.SecondSecantBound
import P21481.ResidualStep
import P21481.SecantErrorScale
import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniform control of every supporting slope, including at the base point.
Test in the direction of the residual at a slightly larger scale than ‖v‖. -/
theorem SecondExpansion.slopes {D : Set E} {f : E → ℝ} {x p : E}
    {A : E →L[ℝ] E} (h : SecondExpansion f x p A) (ho : IsOpen D) (hx : x ∈ D) :
    SlopeExpansion D f x p A := by
  intro ε hε
  let M := 5 + ‖A‖ / 2
  have hm : 0 < M := by unfold M; positivity
  let t := min 1 (ε / M)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have htm : M*t ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hm).mp (min_le_right _ _)
  have hD : ∀ᶠ u in 𝓝 (0:E), x+u ∈ D :=
    (show Continuous (fun u => x+u) by fun_prop).continuousAt.eventually
      (ho.mem_nhds (by simpa using hx))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((h.2 (t^2) (by positivity)).and hD)
  filter_upwards [ball_mem_nhds (0:E) (show 0 < r/2 by positivity)] with v hv
  intro q hq
  rw [mem_ball,dist_zero_right] at hv
  have hl : Tendsto (fun s : ℝ => ε * s) (𝓝[>] ‖v‖) (𝓝 (ε * ‖v‖)) :=
    (show Continuous (fun s : ℝ => ε * s) by fun_prop).continuousWithinAt.tendsto
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv)] with s hs hu
  have hv' := mem_Ioi.mp hs
  have hs' := (norm_nonneg v).trans_lt hv'
  obtain ⟨w,hw,hw',he⟩ := residual_step ht ht' v (q-p-A v) hs' hv'.le
  have hvb : v ∈ ball (0:E) r := by rw [mem_ball,dist_zero_right]; linarith
  have hwb : v+w ∈ ball (0:E) r := by
    rw [mem_ball,dist_zero_right]
    linarith [mem_Iio.mp hu]
  have hsec := second_secant_bound h.1 hq (hb hwb).2 (hb hvb).1 (hb hwb).1
  rw [he] at hsec
  exact (secant_error_scale hs' ht (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hv'.le hw' hw hsec).trans (mul_le_mul_of_nonneg_right htm hs'.le)

end P21481
