import P21481.PlaneKernelMass
import P21481.PlaneKernelMoment
import Mathlib.Analysis.Calculus.MeanValue
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_convolution_error {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} {C : ℝ}
    (hd : ∀ x, DifferentiableAt ℝ f x) (hb : ∀ x, ‖deriv f x‖ ≤ C) (p : ℝ) :
    |(∫ q, f (p-q) * planeK a q) - f p| ≤ C * Real.sqrt a := by
  have h := (planeK_moment_integrable ha).const_mul C
  have he (q : ℝ) : ‖(f (p-q) - f p) * planeK a q‖ ≤ C * (|q| * planeK a q) := by
    have hq := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hd x) (fun x _ => hb x) (mem_univ p) (mem_univ (p-q))
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,Real.norm_eq_abs q] at hq
    rw [norm_mul,Real.norm_of_nonneg (planeK_pos ha q).le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (planeK_pos ha q).le
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hi : Integrable (fun q => (f (p-q) - f p) * planeK a q) :=
    h.mono' (((hc.comp (continuous_const.sub continuous_id')).sub continuous_const).aestronglyMeasurable.mul
      (planeK_integrable ha).aestronglyMeasurable) (Eventually.of_forall he)
  have hj := (planeK_integrable ha).const_mul (f p)
  have hsum : Integrable (fun q => f (p-q) * planeK a q) := by
    simpa only [Pi.add_def,sub_mul,sub_add_cancel] using hi.add hj
  have ht := norm_integral_le_of_norm_le h (Eventually.of_forall he)
  simp only [sub_mul,integral_sub hsum hj,integral_const_mul,planeK_mass ha,mul_one,
    planeK_moment ha,Real.norm_eq_abs] at ht
  exact ht

end
end P21481
