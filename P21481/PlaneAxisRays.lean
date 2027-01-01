import P21481.PlaneRayExponent
import P21481.PlaneAxisDilate
import P21481.PlaneSlopePair
open Filter Topology Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_axis_rays {V : Submodule ℝ E} (h : PlaneGrowthData f V)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (e : V) (he : ‖e‖ = 1) (w : E)
    {T : ℝ → ℝ → ℝ} {X Y : ℝ × ℝ → ℝ}
    (ht : PlaneCoordinates (f ∘ planeChart (e:E) w) X Y T) :
    PlaneRayGrowth (fun p => T p 0) ∧ PlaneRayGrowth (fun p => -T (-p) 0) := by
  have h1 := plane_axis_dilate h e he 1
  simp only [one_mul,one_pow] at h1
  have hm := plane_maximum_positive (fun r : ℝ => hn (r • (e:E))) h1
  have hs (x y : ℝ) : f (x • (e:E)) + X (x,0)*(y-x) ≤ f (y • (e:E)) := by
    simpa [planeChart] using ht.support x 0 y 0
  constructor
  · exact plane_ray_exponent hs (by simpa using hz) hm (plane_axis_dilate h e he)
      h.2.1 (fun p => ht.inverse p 0) (plane_trace_mono ht)
  refine plane_ray_exponent (g := fun r => f ((-r) • (e:E))) (X := fun r => -X (-r,0))
    ?_ (by simpa using hz) hm ?_ h.2.1 ?_ ?_
  · intro x y
    linarith only [hs (-x) (-y)]
  · intro a
    simpa only [neg_mul,neg_sq] using plane_axis_dilate h e he (-a)
  · intro p
    rw [neg_neg,ht.inverse,neg_neg]
  intro p q hp
  exact neg_le_neg (plane_trace_mono ht (neg_le_neg hp))
end P21481
