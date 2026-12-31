import P21481.ProjectedEquation
import P21481.PolarUnit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem conjugate_interior_growth {O : Set E} {G : E → ℝ}
    (ho : IsOpen O) (hc : ConvexOn ℝ O G) (hf : FiniteConjugate O G)
    {e : E} (he : e ∈ O) :
    ∃ r > (0:ℝ), ∃ M : ℝ, ∀ x : E, ⟪e,x⟫ + r*‖x‖ - M ≤ openConjugate O G x := by
  obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds he)
  obtain ⟨M,hM⟩ := (isCompact_closedBall e r).exists_bound_of_continuousOn
    ((hc.continuousOn ho).mono hi)
  refine ⟨r,hr,M,?_⟩
  intro x
  have hn : ‖polarUnit x‖ ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx,polarUnit]
    exact (polarUnit_norm hx).le
  have hy : e + r • polarUnit x ∈ closedBall e r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hn
  have ha : ⟪polarUnit x,x⟫ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    rw [polarUnit,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]
  apply le_trans _ (open_conjugate_lower hf x (hi hy))
  rw [inner_add_left,real_inner_smul_left,ha]
  exact sub_le_sub_left ((le_abs_self _).trans (hM _ hy)) _

end P21481
