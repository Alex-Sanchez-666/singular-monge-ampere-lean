import P21481.PlaneArsinh
namespace P21481
noncomputable section

def planeHeightPrimitive (q y : ℝ) := y * Real.arsinh (q/y) + q * Real.arsinh (y/|q|)

theorem plane_height_deriv (q : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (planeHeightPrimitive q) (Real.arsinh (q/y)) y := by
  by_cases hq : q = 0
  · subst q
    unfold planeHeightPrimitive
    simpa [planeHeightPrimitive] using (hasDerivAt_const y (0 : ℝ))
  have h := ((hasDerivAt_id' y).mul (((hasDerivAt_const y q).div (hasDerivAt_id' y)
    hy.ne').arsinh)).add ((plane_arsinh_deriv hq (hasDerivAt_id' y)).const_mul q)
  have he : 1+(q/y)^2 = (y^2+q^2)/y^2 := by
    rw [div_pow]
    field_simp
  apply h.congr_deriv
  simp only [Pi.div_apply,smul_eq_mul,he,Real.sqrt_div (by positivity : 0 ≤ y^2+q^2),Real.sqrt_sq hy.le]
  field_simp
  ring

end
end P21481
