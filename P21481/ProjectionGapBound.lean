import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem projection_gap_bound (V W : Submodule ℝ E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : ∀ x ∈ Wᗮ, ‖V.starProjection x‖ ≤ a * ‖x‖)
    (hw : ∀ x ∈ Vᗮ, ‖W.starProjection x‖ ≤ b * ‖x‖) :
    ‖V.starProjection - W.starProjection‖ ≤ a+b := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg ha hb)
  intro x
  let y := V.starProjection x - W.starProjection x
  change ‖y‖ ≤ _
  by_cases hy : y = 0
  · rw [hy,norm_zero]; positivity
  have h1 : ‖V.starProjection (Wᗮ.starProjection x)‖ ≤ a * ‖x‖ :=
    (hv _ (Wᗮ.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (Wᗮ.norm_starProjection_apply_le x) ha)
  have h2 : ‖W.starProjection (Vᗮ.starProjection y)‖ ≤ b * ‖y‖ :=
    (hw _ (Vᗮ.starProjection_apply_mem y)).trans
      (mul_le_mul_of_nonneg_left (Vᗮ.norm_starProjection_apply_le y) hb)
  have he : ⟪y,y⟫ = ⟪V.starProjection (Wᗮ.starProjection x),y⟫ -
      ⟪x,W.starProjection (Vᗮ.starProjection y)⟫ := by
    rw [W.starProjection_orthogonal_val,V.starProjection_orthogonal_val,
      V.inner_starProjection_left_eq_right,← W.inner_starProjection_left_eq_right,
      inner_sub_left _ _ (V.starProjection y),inner_sub_right (W.starProjection x),← V.inner_starProjection_left_eq_right x y]
    conv_lhs => lhs; unfold y
    rw [inner_sub_left]
    ring
  have h3 := (real_inner_le_norm _ y).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg y))
  have h4 := (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg x))
  rw [real_inner_self_eq_norm_sq] at he
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
  linarith [(abs_le.mp h4).1]

end P21481
