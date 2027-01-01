import P21481.PlaneMomentLower
import P21481.PlaneNearFromAxis
open MeasureTheory Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_near_axial_reduction {V : Submodule ℝ E} (h : PlaneGrowthData f V)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (e : V) (he : ‖e‖ = 1) (w : Vᗮ) (hw : ‖w‖ = 1)
    {T : ℝ → ℝ → ℝ} (ht : PlaneCoordinates (f ∘ planeChart (e:E) (w:E))
      (planeGradient f (e:E) (w:E) (e:E)) (planeGradient f (e:E) (w:E) (w:E)) T)
    {c : ℝ} (hc' : 0 < c)
    (A : ℝ → ℝ) (heq : A = planeA (fun p => T p 0))
    (hg : Tendsto (fun P => Real.log (A P)/Real.log P) atTop (𝓝 0))
    (hs : ∃ C : ℝ, ∀ᶠ P in atTop, ∀ p, |T p 0|/(P*A P) ≤
      C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P)) :
    ∃ K > (0:ℝ), ∀ᶠ P in atTop,
      Integrable (fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2 *
        planeNearFlux T z.1 z.2) ((volume.restrict (Ioc 0 (planeSplitHeight P))).prod volume) ∧
      |-(∫ y in Ioc 0 (planeSplitHeight P), ∫ p,
        deriv (fun x => planePhi c P x y) p * planeNearFlux T y p) -
        A P * Real.log (planeSplitHeight P/(P*A P))| ≤ K*A P := by
  obtain ⟨K,hK,hi⟩ := plane_chart_inverse_bound h hc hd hz hn e he w hw ht
  refine plane_near_from_axis h hc hd hz hn e he w hw ht hc' A heq ?_ hg hs
  rw [heq]
  filter_upwards [eventually_ge_atTop 1] with P hp
  exact plane_axis_moment_pos ht hK hi hp
end P21481
