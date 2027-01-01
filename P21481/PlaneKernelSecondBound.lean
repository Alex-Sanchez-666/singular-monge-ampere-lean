import P21481.PlaneKernelDecay
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_dpp_relative {L : ℝ} (hl : 0 < L) (p : ℝ) :
    L * |p| * ‖deriv (deriv (planeK (L^2))) p‖ ≤ 18 * planeK (L^2) p := by
  let t := p^2+L^2
  have ht : 0 < t := by unfold t; positivity
  have hr := Real.sqrt_pos.mpr ht
  have hp : L*|p| ≤ t := by
    unfold t
    nlinarith [sq_nonneg (L-|p|),sq_abs p,sq_nonneg p,sq_nonneg L]
  have hn : |15*L^2*p^2-3*L^2*t| ≤ 18*L^2*t := by
    apply abs_le.mpr
    unfold t
    constructor <;> nlinarith [sq_nonneg (L*p),sq_nonneg (L^2)]
  rw [(planeK_dpp (pow_pos hl 2) p).deriv,Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : 0 < 2*Real.sqrt (p^2+L^2)^7),planeK]
  change L*|p| * (|15*L^2*p^2-3*L^2*t|/(2*Real.sqrt t^7)) ≤ 18*(L^2/(2*Real.sqrt t^3))
  field_simp
  rw [show Real.sqrt t ^ 4 = t^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt ht.le]]
  have h := mul_le_mul hp hn (abs_nonneg _) ht.le
  rw [show L^2*(15*p^2-3*t) = 15*L^2*p^2-3*L^2*t by ring]
  apply (mul_le_mul_iff_right₀ hl).mp
  nlinarith only [h]

end
end P21481
