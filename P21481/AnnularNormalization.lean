import P21481.NormalizedTiltedSection
import P21481.AnnulusSubball
import P21481.AnnularEllipsoidModel
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem annular_normalization [FiniteDimensional ℝ E] {d : ℕ} (hd : 0 < d)
    {ω : ℝ} (hω : 0 < ω) :
    let W := modelRadial (E := E) d ω
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∃ A > (0:ℝ),
    ∀ x : E, ∀ r > (0:ℝ), (∀ y ∈ ball x r, ‖y‖ ∈ Ioo (1/2:ℝ) 2) →
    ∀ U : E → ℝ, (∀ y ∈ ball x r, |U y - W y| ≤ A*r^2/8) →
    ∃ s ∈ Ioc (0:ℝ) r, ∃ (g : E) (k : ℝ),
      let S := {y ∈ ball x s | removePlane U g k y < 0}
      closure S ⊆ closedBall x (s/2) ∧ (∀ y ∈ S, -(2*(A*r^2)) ≤ removePlane U g k y) ∧
      ∃ L : E ≃ₗ[ℝ] E,
        (∀ v, a*‖v‖^2 ≤ (3/4*(A*r^2))*‖L v‖^2 ∧ (3/4*(A*r^2))*‖L v‖^2 ≤ b*‖v‖^2) ∧
        ball (0:E) 1 ⊆ (fun y => L (y-x)) '' S ∧
        (fun y => L (y-x)) '' S ⊆ ball (0:E) (3/2) := by
  intro W
  obtain ⟨a,ha,b,hb,ρ,hρ,h⟩ := annular_ellipsoid_model (E := E) hd hω
  let τ := min 1 (ρ/2)
  have ht : 0 < τ := lt_min one_pos (by positivity)
  let A := a/8*τ^2
  have hA : 0 < A := by unfold A; positivity
  refine ⟨a,ha,b,hb,A,hA,?_⟩
  intro x r hr hx U hu
  obtain ⟨T,m,g,z,hm,hb',he⟩ := h x (Ioo_subset_Icc_self (hx _ (mem_ball_self hr)))
  obtain ⟨hi,ho⟩ := annulus_subball hρ hr hx
  refine ⟨τ*r,⟨mul_pos ht hr,mul_le_of_le_one_left hr.le (min_le_left _ _)⟩,g,z+A*r^2,?_⟩
  exact normalized_tilted_section (U := U) (W := W) (x := x) (g := g) (z := z)
    (mul_pos ht hr) ha (show 0 < A*r^2 by positivity)
    (by unfold A; exact le_of_eq (by ring)) le_rfl hm hb'
    (fun y hy => he y (ho hy) (Ioo_subset_Icc_self (hx _ (hi hy))))
    (fun y hy => hu y (hi hy))

end P21481
