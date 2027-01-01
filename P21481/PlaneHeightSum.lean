import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
namespace P21481

theorem plane_height_sum {P H c A N M R D B C : ℝ}
    (hp : 0 < P) (hh : 0 < H) (hc : 0 < c) (ha : 0 < A)
    (hn : |N-A*Real.log (H/(P*A))| ≤ D*A)
    (hm : |M-A*Real.log (P^2/(4*c)/H)| ≤ B*A)
    (hr : |R| ≤ C*A) :
    |N+M+R-A*Real.log (P/A)| ≤ (D+B+C+|Real.log (4*c)|)*A := by
  have he : Real.log (H/(P*A)) + Real.log (P^2/(4*c)/H) =
      Real.log (P/A) - Real.log (4*c) := by
    rw [← Real.log_mul (by positivity) (by positivity),
        ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have he' := congrArg (fun x => A*x) he
  have hl := mul_le_mul_of_nonneg_right (neg_le_abs (Real.log (4*c))) ha.le
  have hu := mul_le_mul_of_nonneg_right (le_abs_self (Real.log (4*c))) ha.le
  rw [abs_le] at hn hm hr ⊢
  constructor <;> linarith
end P21481
