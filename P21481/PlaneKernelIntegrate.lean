import Mathlib.MeasureTheory.Group.Integral
import P21481.PlaneKernelConvolution
import P21481.PlaneKernelHorizontal
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_integrate_translation {L r : ℝ} (hl : 0 < L) (hr : 0 < r)
    {f : ℝ → ℝ} (hc : Continuous f) (p A B : ℝ)
    (he : ∀ q, ‖(f (p-q) - f p) * planeK (r^2) q‖ ≤
      A * (|q| * planeK (r^2) q) + B * planeK (L^2) (p-q)) :
    |(∫ q, f (p-q) * planeK (r^2) q) - f p| ≤ A*r + B := by
  have h1 := (planeK_moment_integrable (pow_pos hr 2)).const_mul A
  have h2 := ((planeK_integrable (pow_pos hl 2)).comp_sub_left p).const_mul B
  have h := h1.add h2
  have hj := planeK_integrable (pow_pos hr 2)
  have hi : Integrable (fun q => (f (p-q) - f p) * planeK (r^2) q) :=
    h.mono' (((hc.comp (continuous_const.sub continuous_id')).sub continuous_const).aestronglyMeasurable.mul
      hj.aestronglyMeasurable) (Eventually.of_forall he)
  have hk := hj.const_mul (f p)
  have hsum : Integrable (fun q => f (p-q) * planeK (r^2) q) := by
    simpa only [Pi.add_def,sub_mul,sub_add_cancel] using hi.add hk
  have ht := norm_integral_le_of_norm_le h (Eventually.of_forall he)
  simp only [Pi.add_apply] at ht
  rw [integral_add h1 h2] at ht
  simp only [sub_mul,integral_sub hsum hk,integral_const_mul,planeK_mass (pow_pos hr 2),mul_one,
    planeK_moment (pow_pos hr 2),Real.sqrt_sq hr.le,Real.norm_eq_abs,
    integral_sub_left_eq_self (planeK (L^2)) volume p,planeK_mass (pow_pos hl 2)] at ht
  exact ht

end
end P21481
