import P21481.PlaneHighSlice
import P21481.PlaneSmoothedMoment
open MeasureTheory
namespace P21481

theorem plane_linear_slice {q : ℝ → ℝ} {c P y M : ℝ} (hc : 0 < c) (hp : 1 ≤ P)
    (hy : 0 < y) (hm : 0 < M) (hq : Continuous q)
    (hg : ∀ p, |q p| ≤ M*(1+|p|)^2) :
    let f := fun p => deriv (fun x => planePhi c P x y) p * (q p/y)
    Integrable f ∧ (∫ p, f p) = -(planeSmoothedMoment c P y q/y) := by
  intro f
  let L := max P (Real.sqrt (4*c*y))
  let k := fun p => deriv (fun x => planePhi c P x y) p
  have hp' := zero_lt_one.trans_le hp
  have hl : 1 ≤ L := hp.trans (le_max_left _ _)
  have hl' := zero_lt_one.trans_le hl
  have hcont : Continuous k := continuous_iff_continuousAt.mpr fun p =>
    (plane_phi_joint1 hc hy hp' p).comp (continuousAt_const.prodMk continuousAt_id)
  have hd (p : ℝ) : |k p| ≤ 4872*L^2/(1+|p|)^4 := by
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4872*L^2)
      (by positivity : 0 < (1+|p|)^4) (show (1+|p|)^4 ≤ (L+|p|)^4 by gcongr))
    unfold L k
    rcases le_total (Real.sqrt (4*c*y)) P with hs|hs
    · rw [max_eq_left hs]
      exact plane_phi_small_decay hc hy hp' hs p
    rw [max_eq_right hs]
    exact plane_phi_large_decay hc hy hp' hs (Real.sq_sqrt (by positivity)) p
  have hi : Integrable (fun p => k p*q p) := by
    apply ((planeWeight_mass one_pos).1.const_mul (2*(4872*L^2)*M)).mono'
      (hcont.mul hq).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    apply (mul_le_mul (hd p) (hg p) (abs_nonneg _) (by positivity)).trans
    unfold planeWeight
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (planeK_lower_bound one_pos p) (by positivity : 0 ≤ 1+|p|))
      (by positivity : 0 ≤ 2*(4872*L^2)*M))
    exact le_of_eq (by field_simp)
  unfold f planeSmoothedMoment
  simp_rw [← mul_div_assoc]
  refine ⟨hi.div_const y,?_⟩
  rw [integral_div,neg_div,neg_neg]
end P21481
