import P21481.PlaneSlopeMoment
open MeasureTheory
namespace P21481
noncomputable section

def planeMomentPair (q : ℝ → ℝ) (P p : ℝ) :=
  -deriv (planeK (P^2)) p * (q p - q (-p))

theorem plane_moment_pair {q : ℝ → ℝ} {P : ℝ} (hp : 0 < P)
    (hi : Integrable (fun p => deriv (planeK (P^2)) p * q p)) :
    Integrable (planeMomentPair q P) ∧ (∫ p, planeMomentPair q P p) = 2*planeA q P := by
  let f := fun p => deriv (planeK (P^2)) p * q p
  have hf : Integrable f := hi
  have he : planeMomentPair q P = fun p => -(f p + f (0-p)) := by
    funext p
    unfold planeMomentPair f
    rw [zero_sub,(planeK_dp (pow_pos hp 2) p).deriv,
      (planeK_dp (pow_pos hp 2) (-p)).deriv,neg_sq]
    ring
  rw [he]
  refine ⟨(hf.add (hf.comp_sub_left 0)).neg,?_⟩
  rw [integral_neg,integral_add hf (hf.comp_sub_left 0),integral_sub_left_eq_self f volume 0]
  change -((∫ p, f p) + ∫ p, f p) = 2 * -(∫ p, f p)
  ring

theorem plane_moment_pair_nonneg {q : ℝ → ℝ} (hm : Monotone q) {P : ℝ} (hp : 0 < P)
    (p : ℝ) : 0 ≤ planeMomentPair q P p := by
  unfold planeMomentPair
  rw [(planeK_dp (pow_pos hp 2) p).deriv,← neg_div,← neg_mul,← neg_mul,neg_neg]
  rcases le_total 0 p with h|h
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (hm (by linarith)))
  exact mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
      (by positivity)) (sub_nonpos.mpr (hm (by linarith)))
end
end P21481
