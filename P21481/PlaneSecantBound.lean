import P21481.PlaneSlopePair
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_secant_bound (h : PlaneCoordinates U X Y T)
    {s y L M : ℝ} (hs : 0 < s) (hy : |y| = s^2) (hsl : s ≤ L)
    (h0 : ∀ q : ℝ, |q| ≤ 2*L → |Y (T q 0,0)| ≤ M)
    (h1 : ∀ q : ℝ, |q| ≤ L → |Y (T q y,y)| ≤ M)
    (p : ℝ) (hp : |p| ≤ L) :
    |T p y-T p 0| ≤ T (p+s) 0-T (p-s) 0 + 2*s*M := by
  have hb (q : ℝ) (hq : |q| ≤ 2*L) :
      -(2*s^2*M) ≤ (p-q)*(T p y-T q 0) := by
    have h2 := (abs_sub _ _).trans (add_le_add (h1 p hp) (h0 q hq))
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg y)
    rw [← abs_mul] at h3
    have h4 := (abs_le.mp h3).2
    rw [hy] at h4
    linarith only [h4,plane_slope_pair h p q y]
  have ha := abs_le.mp hp
  have hplus := hb (p+s) (abs_le.mpr (by constructor <;> linarith))
  have hminus := hb (p-s) (abs_le.mpr (by constructor <;> linarith))
  have a : T (p-s) 0 ≤ T p 0 := plane_trace_mono h (sub_le_self p hs.le)
  have b : T p 0 ≤ T (p+s) 0 := plane_trace_mono h (le_add_of_nonneg_right hs.le)
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ hs).mp
    linarith only [hminus,mul_le_mul_of_nonneg_left b hs.le]
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [hplus,mul_le_mul_of_nonneg_left a hs.le]

end
end P21481
