import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
open Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem open_strict_image {X : Set E} {F : E → E} {J : E → E →L[ℝ] E}
    (ho : IsOpen X) (hd : ∀ z ∈ X, HasStrictFDerivAt F (J z) z)
    (hn : ∀ z ∈ X, (J z).det ≠ 0) : IsOpen (F '' X) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have hu : IsUnit (J z).toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hn z hz))
  have hs : (J z).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨(↑(hu.unit⁻¹) : Module.End ℝ E) y,?_⟩
    change ((↑hu.unit : Module.End ℝ E) * ↑(hu.unit⁻¹)) y = y
    rw [Units.mul_inv]
    rfl
  rw [← (hd z hz).map_nhds_eq_of_surj hs]
  exact image_mem_map (ho.mem_nhds hz)
end P21481
