import P21481.HomogeneousPairAE
import P21481.PolarUnit
import P21481.SingularPolar
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481

theorem radial_power_substitution {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 < a)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0:ℝ), f ((r / a) ^ ((d:ℝ)⁻¹)) =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (a * d * t^(d-1)) * f t := by
  let g := fun t : ℝ => a * t^d
  have hi : g '' Ioi 0 = Ioi 0 := by
    ext r
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mul_pos ha (pow_pos (mem_Ioi.mp ht) _)
    · intro hr
      have hp : 0 < r / a := div_pos hr ha
      refine ⟨(r/a)^((d:ℝ)⁻¹), Real.rpow_pos_of_pos hp _, ?_⟩
      unfold g
      rw [Real.rpow_inv_natCast_pow hp.le hd.ne',mul_div_cancel₀ _ ha.ne']
  have hm : MonotoneOn g (Ioi 0) := by
    intro x hx y _ hxy
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mem_Ioi.mp hx).le hxy _) ha.le
  have hg : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt g (a * d * t^(d-1)) (Ioi 0) t := by
    intro t _
    rw [mul_assoc]
    exact ((hasDerivAt_pow d t).const_mul a).hasDerivWithinAt
  have he := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioi hg hm (fun r => f ((r/a)^((d:ℝ)⁻¹)))
  rw [hi] at he
  refine he.trans (setLIntegral_congr_fun measurableSet_Ioi ?_)
  intro t ht
  dsimp only [g]
  rw [mul_div_cancel_left₀ _ ha.ne',Real.pow_rpow_inv_natCast (mem_Ioi.mp ht).le hd.ne']

end P21481
