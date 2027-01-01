import P21481.PlaneSlopeMoment
open Set
namespace P21481

theorem plane_kernel_band_lower {P p : ℝ} (hp : 0 < P) (h : p ∈ Icc P (2*P)) :
    1/(162*P^2) ≤ -deriv (planeK (P^2)) p := by
  have hp' := hp.trans_le h.1
  have hs : Real.sqrt (p^2+P^2) ≤ 3*P := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [pow_le_pow_left₀ hp'.le h.2 2]
  rw [(planeK_dp (pow_pos hp 2) p).deriv,← neg_div,← neg_mul,← neg_mul,neg_neg]
  calc
    _ = 3*P^2*P/(2*(3*P)^5) := by field_simp; ring
    _ ≤ _ := by gcongr; exact h.1
end P21481
