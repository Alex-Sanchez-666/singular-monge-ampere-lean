import P21481.SectionCone
import Mathlib.Analysis.Calculus.Deriv.Inv
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

noncomputable def angleDerivative (V : Submodule ℝ E) (e y : E) : E →L[ℝ] V :=
  ⟪e,y⟫⁻¹ • (V.orthogonalProjectionOnto -
    (innerSL ℝ e).smulRight (sectionAngle V e y))

theorem sectionAngle_deriv (V : Submodule ℝ E) (hb : 0 < ⟪e,y⟫) :
    HasFDerivAt (sectionAngle V e) (angleDerivative V e y) y := by
  have hi := (hasDerivAt_inv hb.ne').comp_hasFDerivAt y (innerSL ℝ e).hasFDerivAt
  apply (hi.smul V.orthogonalProjectionOnto.hasFDerivAt).congr_fderiv
  ext1 z
  simp [angleDerivative,sectionAngle,smul_smul,sub_eq_add_neg,
    sq, mul_comm,mul_left_comm]

theorem angleDerivative_pair (ξ : V) (e y z : E) :
    ⟪ξ,angleDerivative V e y z⟫ =
      ⟪e,y⟫⁻¹ * (⟪(ξ:E),z⟫ - ⟪e,z⟫ * ⟪ξ,sectionAngle V e y⟫) := by
  simp [angleDerivative,real_inner_smul_right,inner_sub_right]
  exact Or.inl (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ξ z)
end P21481
