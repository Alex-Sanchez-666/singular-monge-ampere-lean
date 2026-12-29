import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import P21481.ConvexRegions

namespace P21481
open Metric Set
open scoped Topology RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E}

/-- A dense selection with values in X gives at least one slope in its
closure at every interior rank. Project a compact part of the graph. -/
theorem exists_slope_in_closure (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hd : ball (0:E) 1 ⊆ closure {x | ∃ y ∈ X, y ∈ slopes (ball 0 1) u x})
    {x : E} (hx : x ∈ ball (0:E) 1) :
    ∃ y ∈ closure X, y ∈ slopes (ball 0 1) u x := by
  have hx' : ‖x‖ < 1 := by simpa using hx
  obtain ⟨a,ha,ha1⟩ := exists_between hx'
  let K := closedBall (0:E) a
  let S := slopes (ball (0:E) 1) u
  let T := slopeRegion S a ∩ closure X
  have ht : IsCompact T := (unitBall_slopeRegion_compact hc ha1).inter_right isClosed_closure
  have hK : K ⊆ ball (0:E) 1 := closedBall_subset_ball ha1
  let G := {p : E × E | p.2 ∈ restrictedSlopes K (ball 0 1) u p.1}
  have hg : IsClosed G := isClosed_restrictedSlopes_graph isClosed_closedBall
    ((hc.continuousOn isOpen_ball).mono hK)
  have hproj := (((isCompact_closedBall (0:E) a).prod ht).inter_right hg).image continuous_fst
  have hmem : x ∈ Prod.fst '' ((K ×ˢ T) ∩ G) := by
    apply closure_minimal _ hproj.isClosed
      (isOpen_ball.inter_closure
        (show x ∈ ball (0:E) a ∩ closure {x | ∃ y ∈ X, y ∈ S x} from
          ⟨by simpa using ha, hd hx⟩))
    rintro z ⟨hz,y,hy,hs⟩
    have hzk : z ∈ K := ball_subset_closedBall hz
    exact ⟨(z,y),⟨⟨hzk,⟨⟨z,by simpa [K] using hzk,hs⟩,subset_closure hy⟩⟩,hzk,hs⟩,rfl⟩
  obtain ⟨⟨z,y⟩,hz,rfl⟩ := hmem
  exact ⟨y,hz.1.2.2,hz.2.2⟩

omit [FiniteDimensional ℝ E] in
/-- Supporting slopes are monotone. -/
theorem monotone_slopes {D : Set E} {x z p q : E} (hx : x ∈ D) (hz : z ∈ D)
    (hp : p ∈ slopes D u x) (hq : q ∈ slopes D u z) :
    ⟪p,z-x⟫ ≤ ⟪q,z-x⟫ := by
  have h := hq x hx
  rw [show x-z = -(z-x) by abel, inner_neg_right] at h
  linarith [hp z hz]

/-- Test monotonicity at a nearby rank along the separating direction. -/
theorem slopes_in_closed_halfspace (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hd : ball (0:E) 1 ⊆ closure {x | ∃ y ∈ X, y ∈ slopes (ball 0 1) u x})
    {v : E} {b : ℝ} (hb : ∀ q ∈ closure X, ⟪q,v⟫ ≤ b)
    {x p : E} (hx : x ∈ ball (0:E) 1) (hp : p ∈ slopes (ball 0 1) u x) :
    ⟪p,v⟫ ≤ b := by
  have hlim : Filter.Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨t,ht,hz⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hlim.eventually (isOpen_ball.mem_nhds hx))).exists
  obtain ⟨q,hq,hqs⟩ := exists_slope_in_closure hc hd hz
  have h := monotone_slopes hx hz hp hqs
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_smul_right] at h
  exact (le_of_mul_le_mul_left h ht).trans (hb q hq)
end P21481
