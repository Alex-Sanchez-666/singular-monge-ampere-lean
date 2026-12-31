import P21481.ScaleMeasure
import Mathlib.Tactic.Linarith
open scoped ENNReal
namespace P21481

theorem radius_compare {r d : ℝ} (hd : 0 ≤ d) :
    let R := (ENNReal.ofReal d)⁻¹
    (ENNReal.ofReal r < R ↔ r*d < 1) ∧ (R < ENNReal.ofReal r ↔ 1 < r*d) := by
  rcases hd.eq_or_lt with h|h
  · subst d
    simp
  dsimp only
  rw [← ENNReal.ofReal_inv_of_pos h, ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr h),
    show (ENNReal.ofReal d⁻¹ < ENNReal.ofReal r) ↔ d⁻¹ < r by
      rw [lt_iff_not_ge,lt_iff_not_ge (a := d⁻¹), ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr hd)]]
  rw [← one_div,lt_div_iff₀ h,div_lt_iff₀ h]
  exact ⟨Iff.rfl,Iff.rfl⟩

end P21481
