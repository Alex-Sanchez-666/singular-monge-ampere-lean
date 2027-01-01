import P21481.PlaneHighGrowth
import P21481.PlaneHighIntegral
import P21481.PlaneAxisRays
import P21481.PlaneChartPowers
open MeasureTheory Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_high_profile {V : Submodule ℝ E} (h : PlaneGrowthData f V)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (e : V) (he : ‖e‖ = 1) (w : Vᗮ) (hw : ‖w‖ = 1)
    {T : ℝ → ℝ → ℝ} (ht : PlaneCoordinates (f ∘ planeChart (e:E) (w:E))
      (planeGradient f (e:E) (w:E) (e:E)) (planeGradient f (e:E) (w:E) (w:E)) T)
    {c : ℝ} (hc' : 0 < c) :
    ∃ D > (0:ℝ), ∀ P : ℝ, 1 ≤ P →
      let μ := (volume.restrict (Ioi (planeSplitHeight P))).prod (volume : Measure ℝ)
      let g := fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2 *
        (planeNearFlux T z.1 z.2 - T z.2 0/z.1)
      Integrable g μ ∧ (∫ z, |g z| ∂μ) ≤ D := by
  obtain ⟨hp,hr⟩ := plane_axis_rays h hz hn e he (w:E) ht
  obtain ⟨D,hD,hv⟩ := plane_chart_powers h.2.2.2 hc hd (e:E) he w hw 16 (by decide)
  obtain ⟨K,hK,hg⟩ := plane_high_growth ht (by simpa [planeChart] using hz)
    (fun x => hn _) hD hv hp hr hc'
  exact plane_high_integral ht hc' hK hg
end P21481
