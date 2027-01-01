import P21481.PlaneRowDecay
import P21481.PlaneShell
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section


def planeTailConstant (c P : ℝ) := (16*(1+1/Real.sqrt (4*c)))^3 * (80000*P^2)

theorem plane_shell_kernel {c P t : ℝ} (hc : 0 < c) (hp : 1 < P) (ht : 0 < t)
    {z : ℝ × ℝ} (hz : z ∈ planeShell t) :
    |deriv (planeRow c P z.1) z.2| ≤ planeTailConstant c P / t^12 := by
  have hy := hz.1
  let d := Real.sqrt (4*c)
  have hd : 0 < d := by unfold d; positivity
  let s := Real.sqrt (4*c*z.1)
  have he : s = d*Real.sqrt z.1 := Real.sqrt_mul (by positivity) _
  have hr : t^4 ≤ 16*(1+1/d)*(1+s+|z.2|) := by
    apply hz.2.1.trans
    unfold planeRadius
    rw [he]
    have hh : 1/d*(d*Real.sqrt z.1) = Real.sqrt z.1 := by field_simp
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh,show 0 ≤ d*Real.sqrt z.1 by positivity,show 0 ≤ d⁻¹ by positivity,
      show 0 ≤ d⁻¹*|z.2| by positivity]
  have hr' := pow_le_pow_left₀ (by positivity) hr 3
  rw [mul_pow,← pow_mul] at hr'
  have hb := plane_row_decay hc hp hy z.2
  apply (le_div_iff₀ (by positivity : 0 < t^12)).mpr
  calc
    _ ≤ |deriv (planeRow c P z.1) z.2| * ((16*(1+1/d))^3*(1+s+|z.2|)^3) :=
      mul_le_mul_of_nonneg_left hr' (abs_nonneg _)
    _ = (16*(1+1/d))^3 * (|deriv (planeRow c P z.1) z.2| * (1+s+|z.2|)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

end
end P21481
