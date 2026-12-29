import P21481.RadialQuadratic
import P21481.RadialJet
import P21481.KernelJet
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

theorem angular_gradient_bound {K : Set E} {c L : ℝ} (a : ℕ)
    (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hk : ContDiffOn ℝ ∞ k W) (hp : ∀ z ∈ W, 0 ≤ k z)
    (hK : IsCompact K) (hi : K ⊆ W) (hc' : 0 < c)
    (hb : ∀ z ∈ K, ∀ v, c*‖v‖^2 ≤ lineSecond k z v)
    (he : ∀ z ∈ W, z ∉ K → 0 < k z ∧ ∀ v,
      (lineFirst k z v)^2 ≤ k z*lineSecond k z v)
    (hL : ∀ z ∈ W, angularIntegral a k z ≤ L) :
    ∃ N : ℝ, ∀ z ∈ W, ∀ v, 0 ≤ lineSecond (angularIntegral a k) z v ∧
      (lineFirst (angularIntegral a k) z v)^2 ≤ N*lineSecond (angularIntegral a k) z v := by
  obtain ⟨M,hM,h⟩ := kernel_line_bound ho hk hp hK hi hc' hb he
  refine ⟨M+L,?_⟩
  intro z hz v
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hk).2
  have hd' := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hd).2
  obtain ⟨h1,h2⟩ := angular_line_derivatives a ho hc h0 hz hk v
  rw [h1,h2]
  have hh := radial_integral_bound (p:=fun y => lineFirst k y v)
    (q:=fun y => lineSecond k y v) (a-1) hc h0 hz hk.continuousOn
    (hd.continuousOn.clm_apply continuousOn_const)
    ((hd'.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const)
    hM hp (fun y hy => h y hy v)
  exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hL z hz)) hh.1)⟩
end P21481
