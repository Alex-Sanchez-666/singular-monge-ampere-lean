import P21481.RadialHessianAction
import P21481.PositiveGaugeUpdateInverse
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

theorem angular_trace_energy (A B C H J : E →ₗ[ℝ] E) (θ Y : E) {h ρ r b : ℝ} {d : ℕ}
    (hn : 0 < d) (hh : 0 < h) (hp : 0 < ρ) (hr : 0 < r) (hb : 1 < b)
    (hy : ⟪θ,Y⟫ = h) (he : r = (d+1:ℝ) * ρ^d / h)
    (hj : ∀ v, J v = ρ⁻¹ • (v - (⟪θ,v⟫ / h) • Y))
    (hs : H.IsSymmetric) (ht : H θ = 0)
    (ha : ∀ v ≠ 0, 0 < ⟪A v,v⟫) (hsA : A.IsSymmetric)
    (hab : ∀ v, A (B v) = v)
    (hi : ∀ v, B v = (ρ/r) • (H v + ((1 / ((d:ℝ)*h)) * ⟪Y,v⟫) • Y))
    (hc : ∀ v, C v = (b / (d+1:ℝ) * ρ ^ (b - (d+1:ℝ))) •
      (A v + ((b/(d+1:ℝ)-1) / ρ^(d+1:ℝ) * ⟪r • θ,v⟫) • (r • θ))) :
    (∀ v ≠ 0, 0 < ⟪C v,v⟫) ∧ ∃ L : E →ₗ[ℝ] E, (∀ v, L (C v) = v) ∧
      LinearMap.trace ℝ E (J.comp (L.comp (LinearMap.adjoint J))) =
        h / (b * ρ^b) * LinearMap.trace ℝ E H ∧
      ⟪h⁻¹ • θ,L (h⁻¹ • θ)⟫ = ρ ^ (2-b) / (b * (b-1)) ∧ J (L (h⁻¹ • θ)) = 0 := by
  have hu := radial_hessian_action A B H θ Y hn hr hh hy hab ht hi
  have hx : r • θ = ((d+1:ℝ) * ρ^((d+1:ℝ)-1)) • (h⁻¹ • θ) := by
    rw [he,add_sub_cancel_right,Real.rpow_natCast,smul_smul,div_eq_mul_inv]
  have hv : ⟪h⁻¹ • θ,ρ • Y⟫ = ρ := by
    rw [real_inner_smul_left,real_inner_smul_right,hy,mul_comm ρ,inv_mul_cancel_left₀ hh.ne']
  have hz : J (ρ • Y) = 0 := by rw [map_smul,(radial_projection_actions J H θ Y hh hy hj hs ht).1,smul_zero]
  obtain ⟨L,hl⟩ := positive_gauge_update_inverse A C hp hb (by positivity) ha hsA hu hx hv hc
  obtain ⟨hpos,hen⟩ := gauge_update_energy A C L J hp hb (by positivity) ha hsA hu hx hv hc hl hz
  exact ⟨hpos,L,hl,radial_trace A B C L H J θ Y hh hp (zero_lt_one.trans hb) hy he
    hj hs ht hab hl hi hc,hen⟩

end P21481
