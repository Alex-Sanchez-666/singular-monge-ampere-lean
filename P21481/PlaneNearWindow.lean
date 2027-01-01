import P21481.PlaneTraceL1
import P21481.PlaneNearApprox
import P21481.PlaneArsinhRoot
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_near_window (h : PlaneCoordinates U X Y T)
    {s L M N : ℝ} (hs : 0 < s) (hsl : s ≤ L)
    (hn : ∀ q : ℝ, |q| ≤ 2*L → |T q 0| ≤ N)
    (hm : ∀ q t : ℝ, |q| ≤ 2*L → |t| ≤ s^2 → |Y (T q t,t)| ≤ M)
    (p : ℝ) (hp : |p| ≤ L) :
    |planeNearFlux T (s^2) p - Real.arsinh (T p 0/s^2)| ≤
      (2/s^2)*planeWindow T s M p ∧
    |planeNearFlux T (s^2) p| ≤ (2/s^2)*planeWindow T s M p + 3*Real.sqrt N/s := by
  have hl : L ≤ 2*L := by linarith
  have hw (y : ℝ) (hy : |y| = s^2) : |T p y - T p 0| ≤ planeWindow T s M p :=
    plane_secant_bound h hs hy hsl
      (fun q hq => hm q 0 hq (by rw [abs_zero]; positivity))
      (fun q hq => hm q y (hq.trans hl) hy.le) p hp
  have h1 := hw (s^2) (abs_of_pos (pow_pos hs 2))
  have h2 := hw (-(s^2)) (by rw [abs_neg,abs_of_pos (pow_pos hs 2)])
  have hh := (plane_near_approx (pow_pos hs 2) T p).trans
    (div_le_div_of_nonneg_right (add_le_add h1 h2) (sq_nonneg s))
  rw [← two_mul,← div_mul_eq_mul_div] at hh
  refine ⟨hh,?_⟩
  have ht := abs_sub_le (planeNearFlux T (s^2) p) (Real.arsinh (T p 0/s^2)) 0
  rw [sub_zero,sub_zero] at ht
  exact ht.trans (add_le_add hh (plane_arsinh_scale hs (hn p (hp.trans hl))))

end
end P21481
