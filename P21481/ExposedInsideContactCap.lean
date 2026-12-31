import P21481.ExposedTest
import P21481.ProjectedEquation
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exposed_inside_contact_cap {Z : Set E} (hc : IsClosed Z)
    {p x : E} (hx : x ∈ Z) (hn : x ≠ 0) (hz : (0:E) ∈ Z → 0 ≤ ⟪p,x⟫)
    {r M : ℝ} (hr : 0 < r) (hb : ∀ z ∈ Z, ⟪p,z⟫ + r*‖z‖ ≤ M) :
    ∃ y ∈ Z, y ≠ 0 ∧ ∃ R > (0:ℝ), ∃ q, ExposesAt (Z ∩ closedBall y R) y q := by
  obtain ⟨T,hmax⟩ := exists_gt (max ‖x‖ ((M-⟪p,x⟫)/(r/2)))
  obtain ⟨hT,hT'⟩ := max_lt_iff.mp hmax
  have ht : 0 < T := (norm_pos_iff.mpr hn).trans hT
  let a := r/2/T
  have ha : 0 < a := by unfold a; positivity
  let F := fun z : E => ⟪p,z⟫ + a*‖z‖^2
  let K := Z ∩ closedBall (0:E) T
  have hk : IsCompact K := (isCompact_closedBall (0:E) T).inter_left hc
  have hx' : x ∈ K := ⟨hx,mem_closedBall_zero_iff.mpr hT.le⟩
  obtain ⟨y,hy,hm⟩ := hk.exists_isMaxOn ⟨x,hx'⟩
    (show Continuous F by unfold F; fun_prop).continuousOn
  have hxy : ⟪p,x⟫ < ⟪p,y⟫ + a*‖y‖^2 :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos ha (pow_pos (norm_pos_iff.mpr hn) 2))) (hm hx')
  have hy0 : y ≠ 0 := by
    intro h
    subst y
    simp at hxy
    exact hxy.not_ge (hz hy.1)
  have hyt : ‖y‖ < T := by
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hy.2)
    intro h
    have he : a*‖y‖^2 = (r/2)*T := by
      rw [h,sq,← mul_assoc]
      unfold a
      rw [div_mul_cancel₀ _ ht.ne']
    rw [div_lt_iff₀ (by positivity)] at hT'
    linarith [hb y hy.1,congrArg (fun t => r*t) h]
  obtain ⟨R,hR,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hyt))
  refine ⟨y,hy.1,hy0,R,hR,_,quadratic_exposes (p := p) ha ?_⟩
  intro z hz'
  exact hm (show z ∈ K from ⟨hz'.1,ball_subset_closedBall (hi hz'.2)⟩)

end P21481
