import P21481.RadialPositionDerivative
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem soft_position_derivative [CompleteSpace E] {g : E → ℝ} {y : E} (hp : 0 < g y)
    (hd : DifferentiableAt ℝ g y) {η : ℝ} (hη : 0 < η) (v : E) :
    fderiv ℝ (fun z => (g z + η)⁻¹ • z) y v =
      (g y / (g y + η)) • fderiv ℝ (fun z => (g z)⁻¹ • z) y v +
      (η / (g y + η)^2 * ⟪gradient g y,v⟫) • ((g y)⁻¹ • y) := by
  have ha := hd.hasGradientAt.hasFDerivAt
  have hs := (hasDerivAt_inv (add_pos hp hη).ne').comp_hasFDerivAt y (ha.add_const η)
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt y ha
  have he := hs.smul (hasFDerivAt_id (𝕜 := ℝ) y)
  have hu := hi.smul (hasFDerivAt_id (𝕜 := ℝ) y)
  change fderiv ℝ (((fun t : ℝ => t⁻¹) ∘ (fun z => g z + η)) • (id : E → E)) y v =
    (g y / (g y + η)) • fderiv ℝ (((fun t : ℝ => t⁻¹) ∘ g) • (id : E → E)) y v + _
  rw [he.fderiv,hu.fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,Function.comp_apply,
    id_eq,show (InnerProductSpace.toDual ℝ E (gradient g y)) v = ⟪gradient g y,v⟫ by rfl,smul_eq_mul,smul_add,smul_smul]
  have hv : g y / (g y + η) * (g y)⁻¹ = (g y + η)⁻¹ := by field_simp
  have hw : g y / (g y + η) * (-(g y ^ 2)⁻¹ * ⟪gradient g y,v⟫) +
      η / (g y + η)^2 * ⟪gradient g y,v⟫ * (g y)⁻¹ =
      -((g y + η)^2)⁻¹ * ⟪gradient g y,v⟫ := by field_simp; ring
  rw [hv,add_assoc,← add_smul,hw]

end P21481
