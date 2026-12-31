import P21481.AngularInverseAE
import P21481.RadialTrace
import P21481.GaugeUpdateEnergy
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem convex_on_of_slopes {D : Set E} {f : E → ℝ} (hc : Convex ℝ D)
    (hh : ∀ z ∈ D, (slopes D f z).Nonempty) : ConvexOn ℝ D f := by
  refine ⟨hc,?_⟩
  intro x hx y hy a b ha hb he
  obtain ⟨p,hp⟩ := hh _ (hc hx hy ha hb he)
  have h₁ := mul_le_mul_of_nonneg_left (hp _ hx) ha
  have h₂ := mul_le_mul_of_nonneg_left (hp _ hy) hb
  rw [inner_sub_right] at h₁ h₂
  rw [smul_eq_mul,smul_eq_mul]
  have ht := congrArg (fun s => s * (f (a • x + b • y) - ⟪p,a • x + b • y⟫)) he
  have hr : ⟪p,a • x + b • y⟫ = a * ⟪p,x⟫ + b * ⟪p,y⟫ := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [ht,hr,h₁,h₂]

end P21481
