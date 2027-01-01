import P21481.PlaneSourceNear
import P21481.PlanePhiSmallDecay
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_trace_growth (h : PlaneCoordinates U X Y T) (hz : U (0,0) = 0)
    {A : ℝ} (ha : 0 ≤ A)
    (hl : ∀ x : ℝ, |x|^5 ≤ A*(1+2*U (x/2,0))^3)
    (t : ℝ) (ht : 1 ≤ t) (q : ℝ) (hq : |q| ≤ 2*t^4) :
    |T q 0| ≤ (1+27*A)*t^6 := by
  let x := |T q 0|
  have hx : 0 ≤ x := abs_nonneg _
  have ht0 := zero_lt_one.trans_le ht
  have h4 : 1 ≤ t^4 := one_le_pow₀ ht
  have h6 : 1 ≤ t^6 := one_le_pow₀ ht
  change x ≤ _
  by_cases hsmall : x ≤ 1
  · exact hsmall.trans (one_le_mul_of_one_le_of_one_le (by linarith) h6)
  have hbig := lt_of_not_ge hsmall
  have hp := zero_lt_one.trans hbig
  have hb := plane_midpoint_comparison h q 0
  rw [neg_zero,hz] at hb
  have hh : 1+2*U (T q 0/2,0) ≤ 3*t^4*x := by
    change 2*U (T q 0/2,0) ≤ |q| * x + 0 + 0 at hb
    linarith only [hb,mul_le_mul_of_nonneg_right hq hx,one_le_mul_of_one_le_of_one_le h4 hbig.le]
  have hh3 := (Odd.strictMono_pow (show Odd 3 from ⟨1,rfl⟩)).monotone hh
  have h5 : x^5 ≤ A*(3*t^4*x)^3 :=
    (hl (T q 0)).trans (mul_le_mul_of_nonneg_left hh3 ha)
  have h2 : x^2 ≤ 27*A*t^12 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hp 3)).mp
    linarith only [h5]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  have hsq : 27*A ≤ (1+27*A)^2 := by nlinarith
  linarith only [h2,mul_le_mul_of_nonneg_right hsq (show 0 ≤ t^12 by positivity)]

end
end P21481
