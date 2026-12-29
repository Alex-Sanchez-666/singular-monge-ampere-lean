import P21481.TiltedValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem stop_lower {D : Set E} {u : E → ℝ} {c e : E} {b v : ℝ}
    (h : c + (8*b) • e ∈ sectionAt D u v) (x : E) (hx : x ∈ D) :
    1+8*b*⟪e,x⟫-v ≤ tiltedValue u c x := by
  have hh := h x hx
  rw [inner_add_left,real_inner_smul_left] at hh
  unfold tiltedValue
  linarith

variable [FiniteDimensional ℝ E]

noncomputable def shearTilt (S : E ≃ₗ[ℝ] E) (c e : E) (b : ℝ) :=
  c + b • e - S.toLinearMap.adjoint c

theorem shear_difference (S : E ≃ₗ[ℝ] E) (u : E → ℝ) (c e x : E) (b : ℝ) :
    u (S x) + ⟪shearTilt S c e b,x⟫ + (-1) - u x =
    tiltedValue u c (S x) + b*⟪e,x⟫ - 1 - tiltedValue u c x := by
  unfold shearTilt tiltedValue
  rw [inner_sub_left,inner_add_left,real_inner_smul_left,LinearMap.adjoint_inner_left]
  change u (S x) + (⟪c,x⟫ + b*⟪e,x⟫ - ⟪c,S x⟫) + (-1) - u x = _
  ring
end P21481
