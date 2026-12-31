import P21481.JointRadialLaw
import Mathlib.LinearAlgebra.Trace
open scoped RealInnerProductSpace
namespace P21481

theorem radial_trace_coefficient {ρ r b h : ℝ} {d : ℕ}
    (hp : 0 < ρ) (hb : 0 < b) (hh : 0 < h)
    (hr : r = (d+1:ℝ) * ρ^d / h) :
    (b / (d+1:ℝ) * ρ ^ (b - (d+1:ℝ)))⁻¹ * r⁻¹ * ρ⁻¹ = h / (b * ρ^b) := by
  rw [hr,Real.rpow_sub hp,Real.rpow_add hp,Real.rpow_one,Real.rpow_natCast]
  field_simp

end P21481
