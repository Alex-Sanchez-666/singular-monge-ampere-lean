import P21481.PlaneRayUpperPower
import P21481.PlaneAxisVerticalCost
import P21481.PlaneInverseComparison
open Filter
namespace P21481

theorem plane_high_growth {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) (hz : U (0,0) = 0) (hn : ∀ x, 0 ≤ U (x,0))
    {D : ℝ} (hd : 0 ≤ D) (hv : ∀ x y : ℝ, |Y (x,y)|^16 ≤ D*(1+|x|+|y|))
    (hp : PlaneRayGrowth (fun p => T p 0)) (hr : PlaneRayGrowth (fun p => -T (-p) 0))
    {c : ℝ} (hc : 0 < c) :
    ∃ K > (0:ℝ), ∀ L p v : ℝ, 1 ≤ L → Real.sqrt (4*c*|v|) ≤ L →
      |T p v| ≤ K*(L+|p|)^((9:ℝ)/8) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((plane_ray_upper_power hp).and
    (plane_ray_upper_power hr))
  let B := max (max 2 R) (Real.sqrt (4*c))⁻¹
  have h2 : 2 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB : 0 < B := by linarith
  refine ⟨4*(1+(1+2*D))*B^((9:ℝ)/8),by positivity,?_⟩
  intro L p v hl hy
  let s := B*(L+|p|)
  have hb : B ≤ s := le_mul_of_one_le_right hB.le (by linarith [abs_nonneg p])
  have hs : 1 ≤ s := by linarith
  have hs' := zero_lt_one.trans_le hs
  have ht : R ≤ s := (le_max_right 2 R).trans ((le_max_left _ _).trans hb)
  have ht' : 2*|p| ≤ s := by
    unfold s
    exact mul_le_mul h2 (le_add_of_nonneg_left (by linarith)) (abs_nonneg _) hB.le
  have hu : |v| ≤ s^2 := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4*c)] at hy
    have hh : Real.sqrt |v| ≤ s := by
      apply (le_inv_mul_iff₀ (by positivity : 0 < Real.sqrt (4*c))).mpr hy |>.trans
      exact mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right (abs_nonneg _))
        (by linarith) hB.le
    exact (Real.sqrt_le_iff.mp hh).2
  apply (plane_inverse_comparison h hn hs' ht' (hR s ht).1 (hR s ht).2
    (plane_axis_vertical_cost h hz hd hv hs hu)
    (plane_axis_vertical_cost h hz hd hv hs (by rwa [abs_neg]))).trans
  unfold s
  rw [Real.mul_rpow hB.le (by positivity)]
  exact le_of_eq (by ring)
end P21481
