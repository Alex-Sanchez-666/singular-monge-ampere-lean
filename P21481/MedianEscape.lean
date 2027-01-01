import P21481.RangeTopology
import P21481.BoundaryNormal
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E}

theorem median_escape (h : RangeTopology u X) (ho : IsOpen X) (hc : Convex ℝ X)
    (hm : gradient u 0 ∈ closure X) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (he : ∀ x : E, ‖x‖ = 1 → gradient u (a • x) ≠ gradient u 0) :
    gradient u 0 ∈ X ∧ gradient (dualBall u) '' X = ball (0:E) 1 := by
  have hi : gradient u 0 ∈ X := by
    by_contra hn
    have hne : X.Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty.mp hh,closure_empty] at hm
      exact hm
    obtain ⟨v,hv,hv'⟩ := boundary_normal ho hc hne hn
    let x := ‖v‖⁻¹ • v
    have hx : ‖x‖ = 1 := norm_smul_inv_norm hv'
    have hb : a • x ∈ ball (0:E) 1 := by
      rwa [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ha.le,hx,mul_one]
    have hN : a • x ∈ outerNormals X (gradient u 0) := by
      intro y hy
      unfold x
      rw [real_inner_smul_left,real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos ha.le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hv y hy))
    apply he x hx
    have hf : a • x ∈ {z ∈ ball (0:E) 1 | gradient u z = gradient u 0} := by
      rw [h.2.2.1]
      exact ⟨hb,hN⟩
    exact hf.2
  obtain ⟨H,_,hF⟩ := h.2.2.2.1 hi
  refine ⟨hi,?_⟩
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [← hF ⟨y,hy⟩]
    exact (H.symm ⟨y,hy⟩).property
  intro hz
  refine ⟨_,(H ⟨z,hz⟩).property,?_⟩
  rw [← hF (H ⟨z,hz⟩),H.symm_apply_apply]
end P21481
