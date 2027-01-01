import P21481.PlaneLowPoint
import P21481.PlaneSlopeMoment
open MeasureTheory Filter
namespace P21481

theorem plane_moment_kernel_error {P r C A : ℝ} (hp : 0 < P) (hr : 0 < r)
    (hC : 1 ≤ C) (ha : 0 < A) {q k : ℝ → ℝ} (hq : Measurable q)
    (hg : ∀ p, |q p|/(P*A) ≤ C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P))
    (he : ∀ p, |deriv k p - deriv (planeK (P^2)) p| ≤ 4848*P*r/(P+|p|)^4) :
    Integrable (fun p => deriv k p * q p) ∧
    |-(∫ p, deriv k p * q p) - planeA q P| ≤ 19392*C*A*(r/P) := by
  have hc := zero_lt_one.trans_le hC
  let f := fun p => deriv k p * q p
  let g := fun p => deriv (planeK (P^2)) p * q p
  have h (p : ℝ) : ‖f p - g p‖ ≤ (9696*C*A*r/P^2) * planeWeight P p := by
    let t := (P+|p|)/P
    have ht : 1 ≤ t := (one_le_div hp).mpr (le_add_of_nonneg_right (abs_nonneg _))
    have hroot : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
    have hq' : |q p| ≤ C*t*t*(P*A) := by
      apply (div_le_iff₀ (by positivity : 0 < P*A)).mp
      exact (hg p).trans (mul_le_mul_of_nonneg_left hroot (by positivity))
    unfold f g
    rw [← sub_mul,Real.norm_eq_abs,abs_mul]
    apply (mul_le_mul (he p) hq' (abs_nonneg _) (by positivity)).trans
    unfold planeWeight t
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (planeK_lower_bound hp p) (by positivity : 0 ≤ P+|p|))
      (by positivity : 0 ≤ 9696*C*A*r/P^2))
    exact le_of_eq (by field_simp; ring)
  obtain ⟨hi,hm⟩ := planeWeight_mass hp
  have hd := hi.const_mul (9696*C*A*r/P^2)
  have hgi : Integrable g := (plane_slope_moment hp (mul_pos hp ha) hC hq hg).1
  have hfm : Measurable f := (measurable_deriv _).mul hq
  have hdi : Integrable (fun p => f p - g p) :=
    hd.mono' (hfm.aestronglyMeasurable.sub hgi.aestronglyMeasurable) (Eventually.of_forall h)
  have hfi : Integrable f := by simpa only [Pi.add_def,sub_add_cancel] using hdi.add hgi
  refine ⟨hfi,?_⟩
  have hl := norm_integral_le_of_norm_le hd (Eventually.of_forall h)
  rw [integral_const_mul,hm,integral_sub hfi hgi,Real.norm_eq_abs] at hl
  unfold planeA
  rw [neg_sub_neg,abs_sub_comm]
  exact hl.trans_eq (by field_simp; ring)
end P21481
