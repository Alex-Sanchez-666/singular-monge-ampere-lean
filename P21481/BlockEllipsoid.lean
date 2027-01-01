import P21481.ReflectInBlock
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


/-- Ellipsoid with radii R on V and L on its orthogonal complement. -/
def blockEllipsoid (V : Submodule ℝ E) (R L : ℝ) : Set E :=
  {x | ‖x‖^2 + ((L/R)^2 - 1) * ‖V.starProjection x‖^2 < L^2}

omit [FiniteDimensional ℝ E] in
theorem norm_square_mix (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a + b = 1) :
    ‖a • x + b • y‖^2 ≤ a * ‖x‖^2 + b * ‖y‖^2 := by
  have h := norm_add_le (a • x) (b • y)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  calc
    _ ≤ (a * ‖x‖^2 + b * ‖y‖^2) * (a+b) := by
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖-‖y‖))]
    _ = _ := by rw [he,mul_one]

theorem block_ellipsoid_data (V : Submodule ℝ E) {R L : ℝ}
    (hr : 0 < R) (hl : R ≤ L) :
    let S := blockEllipsoid V R L
    IsOpen S ∧ Bornology.IsBounded S ∧ Convex ℝ S ∧ (0:E) ∈ S ∧
      ∀ x ∈ S, ∀ y, ‖y‖ = ‖x‖ → ‖V.starProjection y‖ ≤ ‖V.starProjection x‖ → y ∈ S := by
  intro S
  have hp := hr.trans_le hl
  let c := (L/R)^2 - 1
  have hc : 0 ≤ c := sub_nonneg.mpr (one_le_pow₀ ((one_le_div hr).mpr hl))
  have hsub : S ⊆ ball (0:E) L := by
    intro x hx
    change ‖x‖^2 + c * ‖V.starProjection x‖^2 < L^2 at hx
    rw [mem_ball,dist_zero_right]
    nlinarith [mul_nonneg hc (sq_nonneg ‖V.starProjection x‖)]
  refine ⟨isOpen_lt (continuous_norm.pow 2 |>.add
    (continuous_const.mul (V.starProjection.continuous.norm.pow 2))) continuous_const,
    isBounded_ball.subset hsub,?_,?_,?_⟩
  · intro x hx y hy a b ha hb he
    change ‖x‖^2 + c * ‖V.starProjection x‖^2 < L^2 at hx
    change ‖y‖^2 + c * ‖V.starProjection y‖^2 < L^2 at hy
    change ‖a • x+b • y‖^2 + c * ‖V.starProjection (a • x+b • y)‖^2 < L^2
    rw [map_add,map_smul,map_smul]
    have h := mul_le_mul_of_nonneg_left
      (norm_square_mix (V.starProjection x) (V.starProjection y) ha hb he) hc
    have ht := norm_square_mix x y ha hb he
    rcases ha.eq_or_lt with h0|h0
    · subst a
      simp only [zero_add] at he
      simpa [he] using hy
    linarith [mul_lt_mul_of_pos_left hx h0,mul_le_mul_of_nonneg_left hy.le hb,
      congrArg (fun t => t * L^2) he]
  · simp [S,blockEllipsoid,sq_pos_of_pos hp]
  intro x hx y h hle
  change ‖y‖^2 + c * ‖V.starProjection y‖^2 < L^2
  rw [h]
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hle 2) hc)) hx

end P21481
