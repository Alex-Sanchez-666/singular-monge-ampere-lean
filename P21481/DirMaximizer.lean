import P21481.DirDualBounds
import P21481.Graph
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {u f : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem dir_maximizer (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (y : E) :
    ∃ x ∈ K, y ∈ slopes K u x ∧ openConjugate K u y = ⟪x,y⟫ - u x := by
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hne
    (show ContinuousOn (fun z => ⟪z,y⟫ - u z) K from
      (continuousOn_id.inner continuousOn_const).sub hu)
  have hp : y ∈ slopes K u x := by
    intro z hz
    have h : ⟪z,y⟫ - u z ≤ ⟪x,y⟫ - u x := hm hz
    rw [real_inner_comm y z,real_inner_comm y x] at h
    rw [inner_sub_right]
    linarith
  exact ⟨x,hx,hp,(open_conjugate_pair (dir_finite hk hu) hx hp).1⟩

omit [FiniteDimensional ℝ E] in
theorem dir_local_bound {A : Set E} (ha : IsCompact A) (hs : A ⊆ interior K)
    {M : ℝ} (hm : 0 ≤ M) :
    ∃ R : ℝ, ∀ v : E → ℝ, (∀ x ∈ K, |v x| ≤ M) →
      ∀ x ∈ A, ∀ y ∈ slopes K v x, ‖y‖ ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := ha.exists_cthickening_subset_open isOpen_interior hs
  refine ⟨2*M/(δ/2),?_⟩
  intro v hv x hx y hy
  have hsub : closedBall x (δ/2) ⊆ K := by
    intro z hz
    exact interior_subset (hd (thickening_subset_cthickening δ A
      (ball_subset_thickening hx δ (closedBall_subset_ball (half_lt_self hδ) hz))))
  apply slope_norm_le_osc_div (half_pos hδ) (by positivity) hsub _ hy
  intro z hz
  linarith [(abs_le.mp (hv z (hsub hz))).2,(abs_le.mp (hv x (interior_subset (hs hx)))).1]
end P21481
