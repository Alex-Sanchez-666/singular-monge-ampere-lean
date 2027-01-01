import P21481.PlanePhiUpper
import P21481.PlanePhiLower
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

def planeTest (c P p : ℝ) := planePhi c P p - planePhi c 1 p

def planeFlux (c P : ℝ) (B : ℝ → ℝ → ℝ) (p y : ℝ) :=
  planeTest c P p y * deriv (B p) y - deriv (planeTest c P p) y * B p y

def planeTrace (B : ℝ → ℝ → ℝ) (p y : ℝ) := |deriv (B p) y| + |B p y / y|

theorem planeTrace_nonneg (B : ℝ → ℝ → ℝ) (p y : ℝ) : 0 ≤ planeTrace B p y := by
  unfold planeTrace
  positivity

theorem planeFlux_le (c P : ℝ) (B : ℝ → ℝ → ℝ) (p : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖planeFlux c P B p y‖ ≤ (|planeTest c P p y| + y * |deriv (planeTest c P p) y|) *
      planeTrace B p y := by
  rw [Real.norm_eq_abs,planeFlux,planeTrace]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_div,abs_of_pos hy,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (abs_nonneg _)) ?_
  rw [show |deriv (planeTest c P p) y| * |B p y| =
    y * |deriv (planeTest c P p) y| * (|B p y| / y) by field_simp]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)

end
end P21481
