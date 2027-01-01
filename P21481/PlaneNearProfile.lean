import P21481.PlaneNearAxialReduction
import P21481.PlaneAxisRays
import P21481.PlaneAxialPair
open MeasureTheory Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_near_profile {V : Submodule ℝ E} (h : PlaneGrowthData f V)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (e : V) (he : ‖e‖ = 1) (w : Vᗮ) (hw : ‖w‖ = 1)
    {T : ℝ → ℝ → ℝ} (ht : PlaneCoordinates (f ∘ planeChart (e:E) (w:E))
      (planeGradient f (e:E) (w:E) (e:E)) (planeGradient f (e:E) (w:E) (w:E)) T)
    {c : ℝ} (hc' : 0 < c)
    (A : ℝ → ℝ) (heq : A = planeA (fun p => T p 0)) :
    ∃ K > (0:ℝ), ∀ᶠ P in atTop,
      Integrable (fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2 *
        planeNearFlux T z.1 z.2) ((volume.restrict (Ioc 0 (planeSplitHeight P))).prod volume) ∧
      |-(∫ y in Ioc 0 (planeSplitHeight P), ∫ p,
        deriv (fun x => planePhi c P x y) p * planeNearFlux T y p) -
        A P * Real.log (planeSplitHeight P/(P*A P))| ≤ K*A P := by
  obtain ⟨hp,hm⟩ := plane_axis_rays h hz hn e he (w:E) ht
  have ht' : Continuous (fun p => T p 0) :=
    ht.continuous.comp (continuous_id'.prodMk continuous_const)
  obtain ⟨hg,hs⟩ := plane_axial_pair (plane_trace_mono ht) ht' hp hm
  subst A
  exact plane_near_axial_reduction h hc hd hz hn e he w hw ht hc' _ rfl hg hs
end P21481
