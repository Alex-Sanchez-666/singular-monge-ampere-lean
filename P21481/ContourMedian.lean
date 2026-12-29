import P21481.RangeTopology
import P21481.BoundaryNormal
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}

theorem contour_contains_median (h : RangeTopology u X) (ho : IsOpen X)
    (hc : Convex ℝ X) (hm : gradient u 0 ∈ frontier X) (ha : 0 < a) (ha' : a < 1) :
    gradient u 0 ∈ gradient u '' sphere (0:E) a := by
  rw [frontier,ho.interior_eq] at hm
  have hne : X.Nonempty := by
    by_contra hn
    have hh := hm.1
    rw [not_nonempty_iff_eq_empty.mp hn,closure_empty] at hh
    exact hh
  obtain ⟨v,hv,hv'⟩ := boundary_normal ho hc hne hm.2
  have hr : 0 < a/‖v‖ := by positivity
  let z := (a/‖v‖) • v
  have hz : z ∈ sphere (0:E) a := by
    rw [mem_sphere_zero_iff_norm]
    unfold z
    rw [norm_smul,Real.norm_of_nonneg hr.le,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv')]
  have hn : z ∈ outerNormals X (gradient u 0) := by
    intro y hy
    unfold z
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (hv y hy)
  have hh : z ∈ ball (0:E) 1 ∩ outerNormals X (gradient u 0) :=
    ⟨closedBall_subset_ball ha' (sphere_subset_closedBall hz),hn⟩
  rw [← h.2.2.1] at hh
  exact ⟨z,hz,hh.2⟩
end P21481
