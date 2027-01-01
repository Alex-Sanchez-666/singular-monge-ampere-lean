import P21481.PlaneKernelDeltaWidth
import P21481.PlaneKernelWeighted
import P21481.PlaneKernelHeight
import P21481.PlaneKernelUniform
import P21481.PlaneKernelBound
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_weighted_ibp {L r : ℝ} (hr : 0 < r) (hrl : r ≤ L) (p : ℝ) :
    let g := fun q => deriv (planeK (L^2)) (p-q) * (q * planeK (r^2) q)
    Integrable g ∧ |∫ q, g q| ≤ 1616*L*r/(L+|p|)^3 := by
  intro g
  have hl := hr.trans_le hrl
  let f := planeK (L^2)
  let u := fun q => f p - f (p-q)
  let v := fun q => q * planeK (r^2) q
  have hu (q : ℝ) : HasDerivAt u (deriv f (p-q)) q := by
    have h := (planeK_dp (pow_pos hl 2) (p-q)).differentiableAt.hasDerivAt
    simpa only [Function.comp_def,mul_neg_one,neg_neg] using
      (h.comp q ((hasDerivAt_id' q).const_sub p)).const_sub (f p)
  have hv (q : ℝ) : HasDerivAt v (-planeKD r q) q := by
    unfold v planeKD
    convert (hasDerivAt_id' q).mul (planeK_dp (pow_pos hr 2) q).differentiableAt.hasDerivAt using 1
    ring
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hh : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hd : Continuous (deriv f) :=
    continuous_iff_continuousAt.mpr fun x => (planeK_dpp (pow_pos hl 2) x).continuousAt
  have hi := planeK_moment_integrable (pow_pos hr 2)
  have he (q : ℝ) : ‖v q‖ = |q| * planeK (r^2) q := by
    unfold v
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (planeK_pos (pow_pos hr 2) _).le]
  have hg : Integrable g := by
    refine (hi.const_mul (3/(2*L^2))).mono'
      ((hd.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    change ‖deriv f (p-q) * v q‖ ≤ _
    rw [norm_mul,← he]
    exact mul_le_mul_of_nonneg_right (planeK_dp_bound (pow_pos hl 2) _) (norm_nonneg _)
  have huv : Integrable (u*v) := by
    refine (hi.const_mul (4/L+4/L)).mono' (hh.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    rw [Pi.mul_apply,norm_mul,← he]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    have hb (x : ℝ) : ‖f x‖ ≤ 4/L := by
      unfold f
      rw [Real.norm_of_nonneg (planeK_pos (pow_pos hl 2) _).le]
      exact planeK_uniform hl x
    exact add_le_add (hb p) (hb (p-q))
  obtain ⟨hi',hb⟩ := planeK_delta_width hr hrl p
  have heq (q : ℝ) : (f (p-q) - f p) * planeKD r q = u q * -planeKD r q := by
    unfold u
    ring
  change Integrable (fun q => (f (p-q) - f p) * planeKD r q) at hi'
  simp_rw [heq] at hi'
  have ht := integral_mul_deriv_eq_deriv_mul_of_integrable (u:=u) (v:=v)
    (u':=fun q => deriv f (p-q)) (v':=fun q => -planeKD r q)
    (fun q _ => hu q) (fun q _ => hv q) hi' hg huv
  refine ⟨hg,?_⟩
  change |∫ q, (f (p-q) - f p) * planeKD r q| ≤ _ at hb
  simp_rw [heq] at hb
  rw [ht,abs_neg] at hb
  exact hb

end
end P21481
