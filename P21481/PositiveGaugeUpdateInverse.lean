import P21481.AngularInverseAE
import P21481.RadialTrace
import P21481.GaugeUpdateEnergy
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem positive_gauge_update_inverse [FiniteDimensional ℝ E]
    (A C : E →ₗ[ℝ] E) {x y p : E} {ρ b q : ℝ}
    (hp : 0 < ρ) (hb : 1 < b) (hq : 0 < q)
    (ha : ∀ v ≠ 0, 0 < ⟪A v,v⟫) (hs : A.IsSymmetric)
    (hy : A y = (q-1) • x) (hx : x = (q * ρ^(q-1)) • p) (he : ⟪p,y⟫ = ρ)
    (hc : ∀ v, C v = (b / q * ρ ^ (b-q)) •
      (A v + ((b/q-1) / ρ^q * ⟪x,v⟫) • x)) :
    ∃ L : E →ₗ[ℝ] E, ∀ v, L (C v) = v := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hxy : ⟪x,y⟫ = q * ρ^q := by
    rw [hx,real_inner_smul_left,he,Real.rpow_sub hp,Real.rpow_one]
    field_simp
  have hm : q - 1 + (b/q-1) / ρ^q * ⟪x,y⟫ = b - 1 := by
    rw [hxy]
    field_simp
    ring
  have ht := radial_update_positive A C ha hs hy (by rw [hxy]; positivity)
    (by positivity) (hm.symm ▸ sub_pos.mpr hb) hc
  have hi : Function.Injective C := by
    intro u v huv
    by_contra h
    have h' := ht (u-v) (sub_ne_zero.mpr h)
    simp [map_sub,huv] at h'
  let F := LinearEquiv.ofBijective C ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨F.symm.toLinearMap,F.symm_apply_apply⟩

end P21481
