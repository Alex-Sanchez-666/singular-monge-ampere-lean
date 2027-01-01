import P21481.PlaneKernelConvDP
import P21481.PlaneKernelWeightedIBP
import P21481.PlaneKernelWidthError
import P21481.PlaneKernelLinearError
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

/-- Spatial derivative version of the weighted convolution estimate. -/
theorem planeK_derivative_error {L r : ℝ} (hr : 0 < r) (hrl : r ≤ L) (p : ℝ) :
    |deriv (fun x => ∫ q, planeK (L^2) (x-q) * planeK (r^2) q) p -
      deriv (planeK (L^2)) p| ≤ 4848*L*r/(L+|p|)^4 := by
  have hl := hr.trans_le hrl
  let F := fun q => deriv (planeK (L^2)) (p-q) * planeK (r^2) q
  let G := fun q => deriv (planeK (L^2)) (p-q) * (q * planeK (r^2) q)
  obtain ⟨hi,hd⟩ := planeK_conv_dp hl hr p
  obtain ⟨hg,hg'⟩ := planeK_weighted_ibp hr hrl p
  have h := planeK_linear_error hr hrl p
  have he (q : ℝ) : ((p-q)*deriv (planeK (L^2)) (p-q))*planeK (r^2) q = p * F q - G q := by
    unfold F G
    ring
  simp_rw [he] at h
  rw [integral_sub (hi.const_mul p) hg,integral_const_mul] at h
  let e := (∫ q, F q) - deriv (planeK (L^2)) p
  have h1 : |p| * |e| ≤ 2 * (1616*L*r/(L+|p|)^3) := by
    rw [← abs_mul]
    have heq : p*e = (p * (∫ q, F q) - (∫ q, G q) - p * deriv (planeK (L^2)) p) + (∫ q, G q) := by
      unfold e
      ring
    rw [heq,two_mul]
    exact (abs_add_le _ _).trans (add_le_add h hg')
  have h2 : L * |e| ≤ 1616*L*r/(L+|p|)^3 := planeK_dp_width_error hr hrl p
  rw [hd.deriv]
  change |e| ≤ _
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < L+|p|)).mp
  rw [add_mul]
  exact (add_le_add h2 h1).trans_eq (by field_simp; ring)

end
end P21481
