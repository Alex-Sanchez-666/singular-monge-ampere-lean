import P21481.ConvexSupport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}

/-- The normal cone uses all points of X in its defining inequalities. -/
def outerNormals (X : Set E) (m : E) : Set E :=
  {x | ∀ y ∈ X, ⟪x,y-m⟫ ≤ 0}

theorem dual_zero_set (hc : ConvexOn ℝ (ball (0:E) 1) u) (h0 : u 0 = 0) :
    {y | dualBall u y = 0} = slopes (ball 0 1) u 0 := by
  ext y
  constructor
  · intro hy x hx
    have h : ⟪y,x⟫ - u x ≤ dualBall u y := le_ciSup (dualBall_bddAbove hc y) ⟨x,hx⟩
    change dualBall u y = 0 at hy
    rw [sub_zero,h0]
    linarith
  intro hy
  change dualBall u y = 0
  rw [dualBall_eq_of_slope hc (mem_ball_self one_pos) hy,h0,inner_zero_right,sub_zero]

theorem normal_collapse {X : Set E} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hX : ∀ x ∈ ball (0:E) 1, slopes (ball 0 1) u x ⊆ closure X)
    {m : E} (hm : m ∈ slopes (ball 0 1) u 0) {x : E}
    (hx : x ∈ ball (0:E) 1) (hn : x ∈ outerNormals X m) :
    m ∈ slopes (ball 0 1) u x := by
  obtain ⟨p,hp⟩ := slopes_nonempty isOpen_ball hc hx
  have hs : closure X ⊆ {y | ⟪x,y-m⟫ ≤ 0} :=
    closure_minimal (fun y hy => hn y hy)
      (isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)
  have h : ⟪x,p-m⟫ ≤ 0 := hs (hX x hx hp)
  have ht := hp 0 (mem_ball_self one_pos)
  rw [zero_sub,inner_neg_right] at ht
  rw [real_inner_comm,inner_sub_left] at h
  intro z hz
  have h0 := hm z hz
  rw [sub_zero] at h0
  rw [inner_sub_right]
  linarith
end P21481
