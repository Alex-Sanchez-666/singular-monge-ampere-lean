import P21481.Coordinates
import P21481.RadialWidth
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An outer bound in normalized slope coordinates and a lower bound
on every strip width force the paired rank map to be small. -/
theorem rank_norm_from_width (T L : E ≃ₗ[ℝ] E) {t W M : ℝ}
    (ht : 0 < t) (hM : 0 < M)
    (hpair : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    {K : Set E} (hb : L ⁻¹' K ⊆ closedBall (0:E) M)
    (hw : ∀ e : E, ‖e‖ = 1 → ∀ b l : ℝ,
      (∀ y ∈ K, |⟪y,e⟫ - b| ≤ l) → W*t ≤ l)
    (x : E) : W * ‖T x‖ ≤ M * ‖x‖ := by
  by_cases h : T x = 0
  · rw [h,norm_zero,mul_zero]
    positivity
  have hn := norm_pos_iff.mpr h
  let e := ‖T x‖⁻¹ • T x
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
  have hstrip (y : E) (hy : y ∈ K) :
      |⟪y,e⟫ - 0| ≤ (t * (M * ‖x‖)) / ‖T x‖ := by
    obtain ⟨z,rfl⟩ := L.surjective y
    have hz : ‖z‖ ≤ M := by
      simpa using hb (show z ∈ L ⁻¹' K from hy)
    have hi := (abs_real_inner_le_norm z x).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg x))
    unfold e
    rw [sub_zero,real_inner_smul_right,hpair,abs_mul,abs_of_pos (inv_pos.mpr hn),
      abs_mul,abs_of_pos ht,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi ht.le) (inv_pos.mpr hn).le
  have hh := (le_div_iff₀ hn).mp (hw e he 0 _ hstrip)
  apply le_of_mul_le_mul_left _ ht
  linarith

theorem rank_ball_from_width (T L : E ≃ₗ[ℝ] E) {t M R : ℝ}
    (ht : 0 < t) (hM : 0 < M) (hr : 0 < R)
    (hpair : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    {K : Set E} (hb : L ⁻¹' K ⊆ closedBall (0:E) M)
    (hw : ∀ e : E, ‖e‖ = 1 → ∀ b l : ℝ,
      (∀ y ∈ K, |⟪y,e⟫ - b| ≤ l) → (3*M/R)*t ≤ l) :
    T '' ball (0:E) 3 ⊆ ball (0:E) R := by
  rintro _ ⟨x,hx,rfl⟩
  have h := rank_norm_from_width T L ht hM hpair hb hw x
  have hx' : ‖x‖ < 3 := by simpa using hx
  rw [mem_ball,dist_zero_right]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3*M/R by positivity)
  rw [div_mul_cancel₀ _ hr.ne']
  linarith [mul_lt_mul_of_pos_left hx' hM]
end P21481
