import P21481.SchauderMatrix
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (L : (E →L[ℝ] E) →L[ℝ] ℝ)

theorem schMatrix_bound (v : E) : ‖schMatrix L v‖ ≤ ‖L‖ * ‖v‖ := by
  let w := schMatrix L v
  by_cases hw : w = 0
  · change ‖w‖ ≤ _
    rw [hw,norm_zero]; positivity
  have h (x y : E) : L (schRank x y) ≤ ‖L‖ * (‖x‖ * ‖y‖) :=
    (le_abs_self _).trans ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (schRank_norm x y) (norm_nonneg _)))
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw)
  change ‖w‖ * ‖w‖ ≤ _
  rw [← sq,← real_inner_self_eq_norm_sq]
  change ⟪schMatrix L v,w⟫ ≤ _
  rw [schMatrix_inner]
  linarith only [h v w,h w v]

theorem schMatrix_sub (M : (E →L[ℝ] E) →L[ℝ] ℝ) (v : E) :
    schMatrix (L-M) v = schMatrix L v - schMatrix M v := by
  apply ext_inner_right ℝ
  intro w
  simp only [inner_sub_left,schMatrix_inner,sub_apply]
  ring

theorem schMatrix_inverse {a : ℝ} (ha : 0 < a)
    (hl : ∀ v, a * ‖v‖ ^ 2 ≤ L (schRank v v)) :
    ∃ B : E →L[ℝ] E, (∀ v, schMatrix L (B v) = v) ∧
      (∀ v, B (schMatrix L v) = v) ∧ (∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫) ∧
      (∀ v, ‖B v‖ ≤ ‖v‖ / a) := by
  have h (v : E) : ‖v‖ * a ≤ ‖schMatrix L v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
    calc
      _ = a * ‖v‖ ^ 2 := by ring
      _ ≤ _ := hl v
      _ = ⟪schMatrix L v,v⟫ := (schMatrix_diag L v).symm
      _ ≤ _ := real_inner_le_norm _ _
  have hi : Function.Injective (schMatrix L).toLinearMap := by
    intro x y he
    change schMatrix L x = schMatrix L y at he
    have hh := h (x-y)
    rw [map_sub,he,sub_self,norm_zero] at hh
    by_contra hne
    exact (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) ha).not_ge hh
  let F := LinearEquiv.ofBijective (schMatrix L).toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let B := F.symm.toLinearMap.toContinuousLinearMap
  have hr (v : E) : schMatrix L (B v) = v := F.apply_symm_apply v
  refine ⟨B,hr,fun v => F.symm_apply_apply v,?_,?_⟩
  · intro v w
    have hh := schMatrix_symm L (B v) (B w)
    rw [hr,hr] at hh
    exact hh.symm
  · intro v
    apply (le_div_iff₀ ha).mpr
    simpa only [hr] using h (B v)

end P21481
