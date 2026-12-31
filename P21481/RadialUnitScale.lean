import P21481.ModelRadial
open Metric
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_unit_scale {d : ℕ} (hd : 1 < d) (ω : ℝ) {x : E} (hx : x ≠ 0) :
    let t := ‖x‖ ^ (1 + (d:ℝ)⁻¹)
    let γ := 1 - ((d:ℝ)+1)⁻¹
    ∃ y ∈ sphere (0:E) 1, t^γ • y = x ∧ modelRadial d ω y = modelRadial d ω x / t := by
  intro t γ
  have hp := norm_pos_iff.mpr hx
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he : t^γ = ‖x‖ := by
    unfold t γ
    rw [← Real.rpow_mul hp.le,show (1+(d:ℝ)⁻¹)*(1-((d:ℝ)+1)⁻¹) = 1 by
      field_simp
      ring,Real.rpow_one]
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    rw [show y = ‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  refine ⟨y,by simpa [mem_sphere] using hy,?_,?_⟩
  · rw [he]
    exact smul_inv_smul₀ hp.ne' x
  · have ht : 0 < t := by unfold t; positivity
    rw [eq_div_iff ht.ne']
    unfold modelRadial
    rw [hy,Real.one_rpow,mul_one,div_mul_eq_mul_div]

end P21481
