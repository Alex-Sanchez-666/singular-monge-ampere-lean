import P21481.PlaneFixedEnvelope
import P21481.PlaneMomentMeasurable
import P21481.PlanePhiLargeDecay
import P21481.PlaneAxisMeasurable
open MeasureTheory Set
namespace P21481

theorem plane_compact_div {f : ℝ → ℝ} {M b : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc 1 b)))
    (hb : ∀ y ∈ Ioc 1 b, |f y| ≤ M) :
    IntegrableOn (fun y => f y/y) (Ioc 1 b) := by
  have hi : IntegrableOn (fun _ => M) (Ioc 1 b) := integrableOn_const (by simp)
  apply hi.mono'
  · simp_rw [div_eq_mul_inv]
    exact hf.mul (show Measurable (fun y : ℝ => y⁻¹) by fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans hy.1)]
  exact (div_le_self (abs_nonneg _) hy.1.le).trans (hb y hy)

theorem plane_fixed_compact {q : ℝ → ℝ} {M c : ℝ} (hc : 0 < c)
    (hq : Continuous q) (hm : 0 < M) (hg : ∀ p, |q p| ≤ M*(1+|p|)^2)
    {b : ℝ} (hb : 1 ≤ b) :
    IntegrableOn (fun y => planeSmoothedMoment c 1 y q/y) (Ioc 1 b) ∧
    IntegrableOn (fun s => planeA q s/s) (Ioc 1 b) := by
  have hb' := zero_lt_one.trans_le hb
  constructor
  · apply plane_compact_div (M := 4*(4872*(1+4*c*b))*M)
      (plane_moment_measurable hc one_pos hq measurableSet_Ioc
        (fun _ h => zero_lt_one.trans h.1))
    intro y hy
    have hy' := zero_lt_one.trans hy.1
    apply plane_fixed_envelope hm (by positivity : 0 < 4872*(1+4*c*b)) hg
    intro p
    rcases le_total (Real.sqrt (4*c*y)) 1 with h|h
    · apply (plane_phi_small_decay hc hy' one_pos h p).trans
      have hl : (1:ℝ)^2 ≤ 1+4*c*b := by rw [one_pow]; exact le_add_of_nonneg_right (by positivity)
      gcongr
    have he := Real.sq_sqrt (by positivity : 0 ≤ 4*c*y)
    apply (plane_phi_large_decay hc hy' one_pos h he p).trans
    rw [he]
    have hl : 4*c*y ≤ 1+4*c*b :=
      (mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ 4*c)).trans
        (le_add_of_nonneg_left zero_le_one)
    gcongr
  apply plane_compact_div (M := 4*(24*b^2)*M)
    (plane_axis_measurable hq continuous_id' measurableSet_Ioc
      (fun _ h => zero_lt_one.trans h.1))
  intro s hs
  have hs' := zero_lt_one.trans hs.1
  apply plane_fixed_envelope hm (by positivity : 0 < 24*b^2) hg
  intro p
  apply (planeK_dp_decay hs' p).trans
  have h1 := hs.1.le
  have h2 := hs.2
  gcongr
end P21481
