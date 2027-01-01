import P21481.PlaneQuadraticSign
import P21481.LocalHessian
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem plane_form_sign (A : E →L[ℝ] E) (hs : A.toLinearMap.IsSymmetric)
    (hp : ∀ v, 0 ≤ ⟪A v,v⟫) (e w : E)
    (hn : ⟪A e,e⟫*⟪A w,w⟫-⟪A e,w⟫^2 ≠ 0) :
    0 < ⟪A e,e⟫ ∧ 0 < ⟪A e,e⟫*⟪A w,w⟫-⟪A e,w⟫^2 := by
  refine plane_quadratic_sign ?_ hn
  intro x y
  have h := hp (x • e + y • w)
  have he : ⟪A w,e⟫ = ⟪A e,w⟫ := (real_inner_comm _ _).trans (hs e w).symm
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,he] at h
  linarith only [h]

end
end P21481
