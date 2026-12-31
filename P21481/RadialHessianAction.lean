import P21481.AngularInverseAE
import P21481.RadialTrace
import P21481.GaugeUpdateEnergy
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_hessian_action (A B H : E →ₗ[ℝ] E) (θ Y : E) {r ρ h : ℝ} {d : ℕ}
    (hn : 0 < d) (hr : 0 < r) (hh : 0 < h) (hy : ⟪θ,Y⟫ = h)
    (hab : ∀ v, A (B v) = v) (hz : H θ = 0)
    (hi : ∀ v, B v = (ρ/r) • (H v + ((1 / ((d:ℝ)*h)) * ⟪Y,v⟫) • Y)) :
    A (ρ • Y) = ((d+1:ℝ)-1) • (r • θ) := by
  have he : B (((d+1:ℝ)-1) • (r • θ)) = ρ • Y := by
    rw [add_sub_cancel_right,map_smul,map_smul,hi,hz,zero_add,real_inner_comm θ Y,hy,
      smul_smul,smul_smul,smul_smul]
    congr 1
    field_simp
  rw [← he,hab]

end P21481
