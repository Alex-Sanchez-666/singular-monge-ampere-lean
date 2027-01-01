import P21481.PlaneKernelWeighted
import P21481.PlaneKernelHeight
import P21481.PlaneKernelUniform
import P21481.PlaneKernelBound
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_delta_width {L r : ℝ} (hr : 0 < r) (hrl : r ≤ L) (p : ℝ) :
    let g := fun q => (planeK (L^2) (p-q) - planeK (L^2) p) * planeKD r q
    Integrable g ∧ |∫ q, g q| ≤ 1616*L*r/(L+|p|)^3 := by
  intro g
  have hl := hr.trans_le hrl
  let f := planeK (L^2)
  have hd (x : ℝ) : DifferentiableAt ℝ f x := (planeK_dp (pow_pos hl 2) x).differentiableAt
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hD : Continuous (planeKD r) :=
    continuous_iff_continuousAt.mpr fun x => (planeKD_dp hr x).continuousAt
  have hf (x : ℝ) : |f x| ≤ 2 * planeK (L^2) x := by
    unfold f
    rw [abs_of_pos (planeK_pos (pow_pos hl 2) x)]
    linarith [planeK_pos (pow_pos hl 2) x]
  have hf' (x : ℝ) : |f x| ≤ 8*L^2/(L+|x|)^3 := by
    exact ((hf x).trans (mul_le_mul_of_nonneg_left (planeK_decay hl x) (by norm_num))).trans_eq (by ring)
  have hb' (x : ℝ) : ‖deriv f x‖ ≤ 100*L/(L+|x|)^3 := by
    apply (mul_le_mul_iff_right₀ hl).mp
    refine (planeK_dp_relative hl x).trans ((mul_le_mul_of_nonneg_left (planeK_decay hl x) (by norm_num)).trans ?_)
    field_simp
    norm_num

  let A := 800*L/(L+|p|)^3
  let B := 8*r^2/(L+|p|)^3
  have h1 := (planeK_moment_integrable (pow_pos hr 2)).const_mul A
  have h2 := ((planeK_integrable (pow_pos hl 2)).comp_sub_left p).const_mul B
  have h := (h1.add h2).const_mul 2
  have he (q : ℝ) : ‖g q‖ ≤ 2*(A*(|q| * planeK (r^2) q) + B*planeK (L^2) (p-q)) := by
    have hk := planeK_pos (pow_pos hr 2) q
    have hg : ‖g q‖ ≤ 2 * ‖(f (p-q) - f p) * planeK (r^2) q‖ := by
      change ‖(f (p-q) - f p) * planeKD r q‖ ≤ _
      rw [norm_mul,norm_mul,Real.norm_of_nonneg hk.le,Real.norm_eq_abs (planeKD r q)]
      exact (mul_le_mul_of_nonneg_left (planeKD_le hr q) (norm_nonneg _)).trans_eq (by ring)
    refine hg.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rcases le_total |q| ((L+|p|)/2) with hq|hq
    · have hq' := planeK_near_translation hl hd hb' p q hq
      rw [norm_mul,Real.norm_of_nonneg hk.le,← mul_assoc]
      have hp := planeK_pos (pow_pos hl 2) (p-q)
      exact (mul_le_mul_of_nonneg_right hq' hk.le).trans (le_add_of_nonneg_right (by unfold B; positivity))
    exact planeK_far_translation hl hr hf hf' p q hq
  refine ⟨h.mono' (((hc.comp (continuous_const.sub continuous_id')).sub continuous_const).aestronglyMeasurable.mul
    hD.aestronglyMeasurable) (Eventually.of_forall he),?_⟩
  have ht := norm_integral_le_of_norm_le h (Eventually.of_forall he)
  simp only [Pi.add_apply,integral_const_mul,integral_add h1 h2,planeK_moment (pow_pos hr 2),
    Real.sqrt_sq hr.le,integral_sub_left_eq_self (planeK (L^2)) volume p,
    planeK_mass (pow_pos hl 2),mul_one,Real.norm_eq_abs] at ht
  refine ht.trans ?_
  unfold A B
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hrl hr.le]

end
end P21481
