import P21481.SchauderScale
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y : E} {s : ℝ} {u : E → ℝ}

/-- A single estimate at radius one, with the coefficient field acting
on all continuous endomorphisms and ellipticity tested on rank one. -/
def SchauderUnit (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ a K N : ℝ, 0 < a → 0 < K → 0 < N → ∃ C > (0:ℝ),
    ∀ (u : E → ℝ) (L : E → (E →L[ℝ] E) →L[ℝ] ℝ), ∀ J ≥ (0:ℝ),
    (∀ y ∈ ball (0:E) 1, ContDiffAt ℝ 2 u y ∧ |u y| ≤ J ∧
      L y (fderiv ℝ (gradient u) y) = 0 ∧ ‖L y‖ ≤ K ∧
      (∀ v, a*‖v‖^2 ≤ L y ((innerSL ℝ v).smulRight v)) ∧
      ∀ z ∈ ball (0:E) 1, ‖L y - L z‖ ≤ N * Real.sqrt ‖y-z‖) →
    ∀ y ∈ ball (0:E) (1/2), ‖gradient u y‖ ≤ C*J ∧ ‖fderiv ℝ (gradient u) y‖ ≤ C*J ∧
      ∀ z ∈ ball (0:E) (1/2), ‖fderiv ℝ (gradient u) y - fderiv ℝ (gradient u) z‖ ≤
        C*J * Real.sqrt ‖y-z‖

theorem schauder_unit_of_modulus (hm : InteriorSchauderModulus E) : SchauderUnit E := by
  intro a K N ha hK hN
  obtain ⟨C,hC,he⟩ := hm a K N 1 ha hK hN one_pos
  refine ⟨C,hC,?_⟩
  intro u L J hJ hu
  exact he 0 u L J hJ (by simpa using hu)

omit [FiniteDimensional ℝ E] in
theorem schauder_ball_scale (hs : 0 < s) (x : E) {r : ℝ} (hy : y ∈ ball (0:E) r) :
    x + s • y ∈ ball x (s*r) := by
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le]
  exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hs)

omit [FiniteDimensional ℝ E] in
theorem schauder_pair_scale (hs : 0 < s) (x y z : E) :
    ‖(x + s • y) - (x + s • z)‖/s = ‖y-z‖ := by
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hs.le]
  field_simp

omit [FiniteDimensional ℝ E] in
theorem schauder_half_preimage (hs : 0 < s) (hy : y ∈ ball x (s/2)) :
    ∃ p ∈ ball (0:E) (1/2), x + s • p = y := by
  refine ⟨s⁻¹ • (y-x),?_,by rw [smul_inv_smul₀ hs.ne',add_sub_cancel]⟩
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,
    inv_mul_lt_iff₀ hs,← dist_eq_norm]
  simpa [div_eq_mul_inv] using mem_ball.mp hy
end P21481
