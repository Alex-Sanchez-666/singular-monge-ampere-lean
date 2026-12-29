import P21481.Inward
import P21481.DualPairs
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}

theorem boundary_normal (ho : IsOpen X) (hc : Convex ℝ X) (hne : X.Nonempty) (hy : y ∉ X) :
    ∃ n ∈ outerNormals X y, n ≠ 0 := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hc ho hy
  let n := (InnerProductSpace.toDual ℝ E).symm f
  have h (z : E) (hz : z ∈ X) : ⟪n,z-y⟫ > 0 := by
    unfold n
    rw [InnerProductSpace.toDual_symm_apply,map_sub]
    exact sub_pos.mpr (hf z hz)
  refine ⟨-n,?_,?_⟩
  · intro z hz
    rw [inner_neg_left]
    exact neg_nonpos.mpr (h z hz).le
  intro hn
  have hn' := neg_eq_zero.mp hn
  obtain ⟨z,hz⟩ := hne
  have ht := h z hz
  simp [hn'] at ht

omit [FiniteDimensional ℝ E] in
theorem boundary_contact_ray (hx : x ∈ slopes (closure X) (dualBall u) y)
    {n : E} (hn : n ∈ outerNormals X y) :
    x+n ∈ slopes (closure X) (dualBall u) y := by
  have hs : closure X ⊆ {z | ⟪n,z-y⟫ ≤ 0} :=
    closure_minimal (fun z hz => hn z hz)
      (isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)
  intro z hz
  rw [inner_add_left]
  have h : ⟪n,z-y⟫ ≤ 0 := hs hz
  linarith [hx z hz]
end P21481
