import P21481.ChartInnerDist
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem chart_moving_limit {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x)
    (hz : f 0 = 0) (V : Submodule ℝ E) {p c s : ℝ} (hs : 0 < s)
    {R t : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (hd : ∀ n, 0 < diam (sectionAt univ f (t n)))
    (he : ∀ᶠ n in atTop, t n / diam (sectionAt univ f (t n)) = R n / s)
    (hl : ∀ x : E, ‖x‖ ≤ 1/2 →
      Tendsto (fun n => f ((t n / diam (sectionAt univ f (t n))) • x) / t n)
        atTop (𝓝 (c * ‖V.starProjection x‖^p)))
    {x : E} {y : ℕ → E} (hy : Tendsto y atTop (𝓝 x)) (hx : s * ‖x‖ < 1/2) :
    Tendsto (fun n => f (R n • y n)/t n) atTop (𝓝 (c*s^p * ‖V.starProjection x‖^p)) := by
  let b := fun n => t n / diam (sectionAt univ f (t n))
  have hnorm : ‖s • x‖ < 1/2 := by rwa [norm_smul,Real.norm_of_nonneg hs.le]
  have h := hl (s • x) hnorm.le
  rw [map_smul,norm_smul,Real.norm_of_nonneg hs.le,Real.mul_rpow hs.le (norm_nonneg _),
    ← mul_assoc] at h
  have hy' : Tendsto (fun n => s • y n) atTop (𝓝 (s • x)) := tendsto_const_nhds.smul hy
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he,hy'.norm.eventually (gt_mem_nhds hnorm),
    Metric.tendsto_nhds.mp hy' (ε/4) (by positivity),
    Metric.tendsto_nhds.mp h (ε/2) (by positivity)] with n hen hyn hd' hh
  have hi := chart_inner_dist hc hn hz (ht n) (div_pos (ht n) (hd n))
    (mul_div_cancel₀ _ (hd n).ne') (x:=s • y n) (y:=s • x) (le_of_lt hyn) hnorm.le
  have eq : b n • s • y n = R n • y n := by
    rw [smul_smul,show b n = R n / s from hen,div_mul_cancel₀ _ hs.ne']
  change dist (f (b n • s • y n)/t n) (f (b n • s • x)/t n) ≤ _ at hi
  rw [eq] at hi
  apply lt_of_le_of_lt (dist_triangle _ (f (b n • s • x)/t n) _)
  exact (add_lt_add (hi.trans_lt (by linarith : 2 * dist (s • y n) (s • x) < ε/2)) hh).trans_le
    (add_halves ε).le

end P21481
