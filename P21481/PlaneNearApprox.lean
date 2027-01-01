import P21481.PlaneNearError
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


def planeNearFlux (T : ℝ → ℝ → ℝ) (y p : ℝ) :=
  (Real.arsinh (T p y / y) - (T p y - T p 0)/y +
    (Real.arsinh (T p (-y) / y) - (T p (-y) - T p 0)/y))/2

theorem plane_near_approx {y : ℝ} (hy : 0 < y) (T : ℝ → ℝ → ℝ) (p : ℝ) :
    |planeNearFlux T y p - Real.arsinh (T p 0 / y)| ≤
      (|T p y-T p 0|+|T p (-y)-T p 0|)/y := by
  have h1 := abs_le.mp (plane_near_error hy (T p y) (T p 0))
  have h2 := abs_le.mp (plane_near_error hy (T p (-y)) (T p 0))
  rw [add_div]
  rw [mul_div_assoc] at h1 h2
  unfold planeNearFlux
  apply abs_le.mpr
  constructor <;> linarith

theorem plane_near_continuous (h : PlaneCoordinates U X Y T) (y : ℝ) :
    Continuous (planeNearFlux T y) := by
  have ht (t : ℝ) : Continuous (fun p => T p t) :=
    h.continuous.comp (continuous_id'.prodMk continuous_const)
  have hf (t : ℝ) : Continuous (fun p => Real.arsinh (T p t/y) - (T p t-T p 0)/y) :=
    (Real.continuous_arsinh.comp ((ht t).div_const y)).sub (((ht t).sub (ht 0)).div_const y)
  exact ((hf y).add (hf (-y))).div_const 2

end
end P21481
