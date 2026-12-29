import P21481.IntegralQuadratic
import P21481.WeightedRadial
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}
omit [FiniteDimensional ℝ E] in
theorem radial_integral_bound {p q : E → ℝ} {M : ℝ} (n : ℕ)
    (hc : Convex ℝ W) (h0 : 0 ∈ W) (hw : w ∈ W)
    (hk : ContinuousOn k W) (hp : ContinuousOn p W) (hq : ContinuousOn q W)
    (hM : 0 < M) (hn : ∀ z ∈ W, 0 ≤ k z)
    (hb : ∀ z ∈ W, 0 ≤ q z ∧ (p z)^2 ≤ (M+k z)*q z) :
    0 ≤ weightedRadial (n+1+1) q w ∧
    (weightedRadial (n+1) p w)^2 ≤ (M+weightedRadial n k w)*weightedRadial (n+1+1) q w := by
  have hm : ∀ r ∈ Icc (0:ℝ) 1, r • w ∈ W := by
    intro r hr
    exact segment_mem_domain hc h0 hw (by rwa [uIcc_of_le zero_le_one])
  have hi := weighted_integrable n hc h0 hw hk
  have hj : IntervalIntegrable (fun _ : ℝ => M) volume 0 1 := intervalIntegrable_const
  have hu : (∫ r : ℝ in 0..1, M+r^n • k (r • w)) = M+weightedRadial n k w := by
    rw [intervalIntegral.integral_add hj hi]
    simp [weightedRadial]
  have hpos : 0 ≤ weightedRadial n k w :=
    intervalIntegral.integral_nonneg zero_le_one fun r hr =>
      mul_nonneg (pow_nonneg hr.1 _) (hn _ (hm r hr))
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun r hr =>
      mul_nonneg (pow_nonneg hr.1 _) (hb _ (hm r hr)).1
  rw [← hu]
  apply integral_quadratic (hj.add hi) (weighted_integrable _ hc h0 hw hp)
    (weighted_integrable _ hc h0 hw hq)
  · intro r hr
    have h := hm r hr
    have h1 := hn _ h
    obtain ⟨h2,h3⟩ := hb _ h
    have hr0 := hr.1
    have h4 : r^n*(M+k (r • w)) ≤ M+r^n*k (r • w) := by
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left hM.le (pow_le_one₀ hr0 hr.2)) le_rfl
    simp only [smul_eq_mul,pow_succ]
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg (r^n*r)),
      mul_le_mul_of_nonneg_right h4 (show 0 ≤ r^n*r*r*q (r • w) by positivity)]
  · rw [hu]
    positivity
end P21481
