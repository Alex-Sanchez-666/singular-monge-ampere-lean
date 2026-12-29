import P21481.ShortSpace
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem rank_convexOn (T : E ≃ₗ[ℝ] E) {D : Set E} {u : E → ℝ}
    (hc : ConvexOn ℝ D u) {t : ℝ} (ht : 0 < t) :
    ConvexOn ℝ (T ⁻¹' D) (fun x => u (T x)/t) := by
  refine ⟨hc.1.linear_preimage T.toLinearMap,?_⟩
  intro x hx y hy a b ha hb hab
  have H := hc.2 (show T x ∈ D from hx) (show T y ∈ D from hy) ha hb hab
  simp only [map_add,map_smul,smul_eq_mul] at H ⊢
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right H ht.le

theorem rank_interior (T : E ≃ₗ[ℝ] E) [FiniteDimensional ℝ E]
    {R : ℝ} {x : E} (hx : T x ∈ ball (0:E) R) :
    x ∈ interior (T ⁻¹' closedBall (0:E) R) := by
  have hT : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  exact interior_maximal (preimage_mono ball_subset_closedBall)
    (isOpen_ball.preimage hT) hx
end P21481
