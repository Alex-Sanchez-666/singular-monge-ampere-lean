import P21481.PlaneKernelMass
import P21481.PlaneKernelMoment
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

def planeWeight (L p : ℝ) := (L+|p|) * planeK (L^2) p

theorem planeWeight_mass {L : ℝ} (hl : 0 < L) :
    Integrable (planeWeight L) ∧ (∫ p, planeWeight L p) = 2*L := by
  have h := (planeK_integrable (pow_pos hl 2)).const_mul L
  have hi := planeK_moment_integrable (pow_pos hl 2)
  unfold planeWeight
  simp_rw [add_mul]
  refine ⟨h.add hi,?_⟩
  rw [integral_add h hi,integral_const_mul,planeK_mass (pow_pos hl 2),
    planeK_moment (pow_pos hl 2),Real.sqrt_sq hl.le]
  ring

theorem planeK_lower_bound {L : ℝ} (hl : 0 < L) (p : ℝ) :
    L^2/(2*(L+|p|)^3) ≤ planeK (L^2) p := by
  have hs : Real.sqrt (p^2+L^2) ≤ L+|p| := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [sq_abs p,mul_nonneg hl.le (abs_nonneg p)]⟩
  exact div_le_div_of_nonneg_left (sq_nonneg L) (by positivity : 0 < 2*Real.sqrt (p^2+L^2)^3)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 3) (by norm_num))

end
end P21481
