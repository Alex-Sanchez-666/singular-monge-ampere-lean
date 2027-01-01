import P21481.PlaneSourceNear
import P21481.PlanePhiSmallDecay
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_vertical_shell {c B : ℝ} (hc : 0 < c) (hb : 0 ≤ B)
    (hv : ∀ p y, |Y (T p y,y)| ≤ B*Real.sqrt (1+|p|+Real.sqrt (4*c*|y|)))
    (t : ℝ) (ht : 1 ≤ t) (q u : ℝ) (hq : |q| ≤ 2*t^4) (hu : |u| ≤ (t^4)^2) :
    |Y (T q u,u)| ≤ B*Real.sqrt (3+Real.sqrt (4*c))*t^2 := by
  have ht0 := zero_lt_one.trans_le ht
  have h1 := Real.sqrt_le_iff.mpr ⟨show 0 ≤ t^4 by positivity,hu⟩
  have h2 : 1+|q|+Real.sqrt (4*c*|u|) ≤ (3+Real.sqrt (4*c))*t^4 := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4*c)]
    linarith only [hq,show 1 ≤ t^4 from one_le_pow₀ ht,
      mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (4*c))]
  apply (hv q u).trans
  have he : Real.sqrt (t^4) = t^2 := by
    rw [show t^4 = (t^2)^2 by ring,Real.sqrt_sq (sq_nonneg t)]
  have hh := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_mul (by positivity : 0 ≤ 3+Real.sqrt (4*c)),he] at hh
  rw [mul_assoc B (Real.sqrt (3+Real.sqrt (4*c)))]
  exact mul_le_mul_of_nonneg_left hh hb

end
end P21481
