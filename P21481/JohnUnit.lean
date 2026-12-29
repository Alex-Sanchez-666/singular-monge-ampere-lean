import P21481.JohnVariation
import P21481.JohnTrial
import P21481.RankDet
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A maximal unit ball forces the sharp outer radius d. -/
theorem john_unit {K : Set E} (hk : Convex ℝ K) (hb : closedBall (0:E) 1 ⊆ K)
    (hmax : ∀ a : E, ∀ F : E →ₗ[ℝ] E, (∀ z : E, ‖z‖ ≤ 1 → a + F z ∈ K) →
        |LinearMap.det F| ≤ 1) :
    K ⊆ closedBall (0:E) (Module.finrank ℝ E : ℝ) := by
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_cases hz : x = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
  have hex : ⟪e,x⟫ = ‖x‖ := by
    unfold e
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
      inv_mul_cancel₀ hn.ne',one_mul]
  apply john_variation_bound
  intro h hh hl
  let d := 1+h+h^2
  let f := h • (innerSL ℝ e).toLinearMap
  have hd : 0 < d := by unfold d; positivity
  have H := hmax (d⁻¹ • (h • x - h • e)) (d⁻¹ • (LinearMap.id + f.smulRight x)) (by
    intro z hzn
    have ht := john_trial_mem hk hb hx he hzn hh hl
    simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,
      LinearMap.smulRight_apply,f,ContinuousLinearMap.coe_coe,show innerSL ℝ e z = ⟪e,z⟫ by rfl,smul_eq_mul]
    rw [← smul_add,show h • x - h • e + (z + (h*⟪e,z⟫) • x) =
      z - h • e + (h*(1+⟪e,z⟫)) • x by rw [mul_add,mul_one,add_smul]; abel]
    exact ht)
  rw [LinearMap.det_smul,det_rank_update,inv_pow] at H
  have hf : f x = h * ‖x‖ := by simp [f,hex]
  rw [hf] at H
  have H' := (inv_mul_le_iff₀ (pow_pos hd _)).mp ((le_abs_self _).trans H)
  simpa [d] using H'
end P21481
