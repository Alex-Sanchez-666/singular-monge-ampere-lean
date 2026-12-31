import P21481.AngularInverseAE
import P21481.RadialTrace
import P21481.GaugeUpdateEnergy
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem radial_position_derivative {g : E → ℝ} {y θ Y : E} {h : ℝ}
    (hp : 0 < g y) (hy : y = g y • Y) (hd : DifferentiableAt ℝ g y)
    (he : gradient g y = h⁻¹ • θ) (v : E) :
    fderiv ℝ (fun z => (g z)⁻¹ • z) y v =
      (g y)⁻¹ • (v - (⟪θ,v⟫ / h) • Y) := by
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt y hd.hasGradientAt.hasFDerivAt
  have hz := hi.smul (hasFDerivAt_id (𝕜 := ℝ) y)
  have haux : (g y)⁻¹ • y = Y := by
    calc
      _ = (g y)⁻¹ • (g y • Y) := congrArg ((g y)⁻¹ • ·) hy
      _ = _ := inv_smul_smul₀ hp.ne' _
  rw [← haux]
  change fderiv ℝ (((fun t : ℝ => t⁻¹) ∘ g) • (id : E → E)) y v = _
  simp [hz.fderiv,he,smul_smul,sub_eq_add_neg,
    div_eq_mul_inv,sq,mul_comm,mul_left_comm,mul_assoc]

end P21481
