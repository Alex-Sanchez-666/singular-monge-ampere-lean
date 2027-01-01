import P21481.PlaneSectionProfile
import P21481.PlaneAxialSection
open Set Metric Filter Topology Real
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}

theorem plane_section_ceiling {t b a : ℝ} (ht : 1 < t) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ x : E, ‖x‖ = a → f (√(t*log t) • x)/t ≤ b) :
    diam (sectionAt univ f t)/√(t/log t) ≤ 2*(1+b)/a := by
  have ht' := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hp : 0 < √(t/log t) := by positivity
  have bound (y : E) (hy : y ∈ sectionAt univ f t) :
      ‖y‖ ≤ (1+b)/a*√(t/log t) := by
    by_cases h0 : y = 0
    · rw [h0,norm_zero]
      positivity
    let u := ‖y‖⁻¹ • y
    have hu : ‖u‖ = 1 := norm_smul_inv_norm h0
    have hi : ⟪y,u⟫ = ‖y‖ := by
      unfold u
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
      have hn := norm_pos_iff.mpr h0
      field_simp
    have hf := (div_le_iff₀ ht').mp (h (a • u) (by rw [norm_smul,hu,Real.norm_of_nonneg ha.le,mul_one]))
    have hh := hy (√(t*log t) • a • u) (mem_univ _)
    rw [real_inner_smul_right,real_inner_smul_right,hi] at hh
    apply le_of_mul_le_mul_left _ (show 0 < √(t*log t)*a by positivity)
    calc
      _ ≤ (1+b)*t := by linarith
      _ = _ := by
        conv_lhs => rw [← plane_section_units ht]
        field_simp
  apply (div_le_iff₀ hp).mpr
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  rw [mul_div_assoc (2:ℝ)]
  linarith [dist_le_norm_add_norm x y,bound x hx,bound y hy]
end P21481
