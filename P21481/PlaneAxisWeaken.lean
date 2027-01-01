import P21481.PlaneSourceNear
import P21481.PlanePhiSmallDecay
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_axis_weaken {A : ℝ} (ha : 0 ≤ A)
    (hu : ∀ x : ℝ, 0 ≤ U (x,0))
    (hl : ∀ x : ℝ, |x|^5 ≤ A*(1+2*U (x/2,0))^3) (x : ℝ) :
    |x| * Real.sqrt |x| ≤ (1+A)*(1+2*U (x/2,0)) := by
  have h := hu (x/2)
  by_cases hx : |x| ≤ 1
  · have hs : Real.sqrt |x| ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using hx⟩
    exact ((mul_le_mul_of_nonneg_left hs (abs_nonneg x)).trans (by simpa using hx : |x| * 1 ≤ 1)).trans
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have hx1 := (lt_of_not_ge hx).le
  have hs : Real.sqrt |x| ≤ |x| :=
    Real.sqrt_le_iff.mpr ⟨abs_nonneg _,by nlinarith⟩
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  calc
    _ = |x|^4*Real.sqrt |x| := by
      rw [mul_pow,pow_succ (Real.sqrt |x|) 2,Real.sq_sqrt (abs_nonneg x)]
      ring
    _ ≤ |x|^5 := by
      rw [pow_succ |x| 4]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      rw [mul_pow]
      exact (hl x).trans (mul_le_mul_of_nonneg_right
        (by nlinarith [show 0 ≤ A^3 by positivity] : A ≤ (1+A)^3) (by positivity))

end
end P21481
