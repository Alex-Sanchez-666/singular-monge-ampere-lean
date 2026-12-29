import P21481.ContourInverse
import P21481.ContourMedian
import Mathlib.Analysis.Convex.Topology
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}

theorem contour_frontier (h : RangeTopology u X) (ho : IsOpen X)
    (hc : Convex ℝ X) (hm : gradient u 0 ∈ closure X) (ha : 0 < a) (ha' : a < 1) :
    frontier (gradient u '' closedBall (0:E) a) = gradient u '' sphere (0:E) a := by
  let Q := gradient u
  let F := gradient (dualBall u)
  let C := Q '' closedBall (0:E) a
  have hi : closedBall (0:E) a ⊆ ball (0:E) 1 := closedBall_subset_ball ha'
  have hclosed : IsClosed C := ((isCompact_closedBall (0:E) a).image_of_continuousOn
    (h.1.mono hi)).isClosed
  obtain ⟨h1,h2⟩ := contour_inverse h ho hm
  have hsub : C ⊆ closure X := by
    rintro _ ⟨x,hx,rfl⟩
    exact (h1 x (hi hx)).1
  have hne : (interior X).Nonempty := by
    rw [ho.interior_eq]
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,closure_empty] at hm
    exact hm
  have hint : interior C ⊆ X := by
    have hh := interior_mono hsub
    rwa [hc.interior_closure_eq_interior_of_nonempty_interior hne,ho.interior_eq] at hh
  have hball : interior (closedBall (0:E) a) = ball (0:E) a := by
    rw [← closure_ball _ ha.ne',(convex_ball (0:E) a).interior_closure_eq_interior_of_nonempty_interior,
      isOpen_ball.interior_eq]
    rw [isOpen_ball.interior_eq]
    exact ⟨0,mem_ball_self ha⟩
  rw [frontier,hclosed.closure_eq]
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hn⟩
    by_cases hX : Q x ∈ X
    · refine ⟨x,?_,rfl⟩
      rw [mem_sphere_zero_iff_norm]
      refine le_antisymm (mem_closedBall_zero_iff.mp hx) (not_lt.mp ?_)
      intro hlt
      have hf : F (Q x) ∈ ball (0:E) a := by
        rw [show F (Q x) = x from (h1 _ (hi hx)).2 hX]
        exact mem_ball_zero_iff.mpr hlt
      apply hn
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [ho.mem_nhds hX,
        (h.2.1.continuousAt (ho.mem_nhds hX)).preimage_mem_nhds (isOpen_ball.mem_nhds hf)]
        with z hz hfz
      exact ⟨F z,ball_subset_closedBall hfz,h2 z hz⟩
    have he : Q x = Q 0 := by
      by_contra hneq
      have hm' : Q 0 ∈ frontier X := by
        rw [frontier,ho.interior_eq]
        refine ⟨hm,?_⟩
        intro h0
        exact hX ((quantile_inverse_on (h.2.2.2.1 h0)).1 _ (hi hx)).1
      have hN : x ∉ outerNormals X (Q 0) := by
        intro hn'
        have hh : x ∈ ball (0:E) 1 ∩ outerNormals X (gradient u 0) := ⟨hi hx,hn'⟩
        rw [← h.2.2.1] at hh
        exact hneq hh.2
      exact hX ((quantile_inverse_on (h.2.2.2.2 hm').1).1 _ ⟨hi hx,hN⟩).1
    have hm' : Q 0 ∈ frontier X := by
      rw [frontier,ho.interior_eq]
      exact ⟨hm,he ▸ hX⟩
    change Q x ∈ _
    rw [he]
    exact contour_contains_median h ho hc hm' ha ha'
  rintro ⟨x,hx,rfl⟩
  have hx' := hi (sphere_subset_closedBall hx)
  refine ⟨⟨x,sphere_subset_closedBall hx,rfl⟩,?_⟩
  intro hi'
  have hxint : x ∈ interior (closedBall (0:E) a) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_ball.mem_nhds hx',
      (h.1.continuousAt (isOpen_ball.mem_nhds hx')).preimage_mem_nhds
        (isOpen_interior.mem_nhds hi')] with z hz hz'
    have hX := hint hz'
    obtain ⟨w,hw,he⟩ := (show Q z ∈ C from interior_subset hz')
    have heq : z = w := by
      calc
        z = F (Q z) := ((h1 _ hz).2 hX).symm
        _ = F (Q w) := by rw [he]
        _ = w := (h1 _ (hi hw)).2 (by change Q w ∈ X; rw [he]; exact hX)
    exact heq.symm ▸ hw
  rw [hball,mem_ball_zero_iff,mem_sphere_zero_iff_norm.mp hx] at hxint
  exact lt_irrefl _ hxint
end P21481
