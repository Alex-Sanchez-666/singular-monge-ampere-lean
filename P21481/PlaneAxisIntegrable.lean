import P21481.PlaneSlopeMoment
import P21481.PlaneSlopePair
open MeasureTheory
namespace P21481

theorem plane_axis_integrable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) {K : ℝ} (hk : 0 ≤ K)
    (hi : ∀ p v, |T p v| ≤ K*(1+|p|+|v|)^2)
    {P : ℝ} (hp : 1 ≤ P) :
    Integrable (fun p => deriv (planeK (P^2)) p * T p 0) := by
  have hp' := zero_lt_one.trans_le hp
  have ht : Continuous (fun p => T p 0) :=
    h.continuous.comp (continuous_id'.prodMk continuous_const)
  refine (plane_kernel_envelope hp' (by positivity : 0 ≤ K*P^2) ht.aestronglyMeasurable ?_).1
  intro p
  apply (hi p 0).trans
  simp only [abs_zero,add_zero]
  rw [div_pow,show K*P^2*((P+|p|)^2/P^2) = K*(P+|p|)^2 by field_simp]
  gcongr

theorem plane_trace_strict {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) : StrictMono (fun p => T p 0) := by
  intro p q hp
  refine lt_of_le_of_ne (plane_trace_mono h hp.le) ?_
  intro he
  have he' := h.inverse p 0
  change T p 0 = T q 0 at he
  rw [he,h.inverse] at he'
  exact hp.ne he'.symm
end P21481
