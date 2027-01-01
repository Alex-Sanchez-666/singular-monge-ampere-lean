import P21481.PlaneCombinedHeight
import P21481.PlaneFixedBalance
open MeasureTheory Set Filter
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_moment_balance {V : Submodule ℝ E} (h : PlaneGrowthData f V)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (e : V) (he : ‖e‖ = 1) (w : Vᗮ) (hw : ‖w‖ = 1)
    {T : ℝ → ℝ → ℝ} (ht : PlaneCoordinates (f ∘ planeChart (e:E) (w:E))
      (planeGradient f (e:E) (w:E) (e:E)) (planeGradient f (e:E) (w:E) (w:E)) T)
    {c : ℝ} (hc' : 0 < c) :
    ∃ K > (0:ℝ), ∀ᶠ P in atTop,
      let q := fun p => T p 0
      let A := planeA q P
      let H := planeSplitHeight P
      let b := planeCrossHeight c P
      |-(∫ y in Ioc 0 H, ∫ p, deriv (fun x => planePhi c P x y) p * planeNearFlux T y p) +
        (∫ y in Ioc H b, planeSmoothedMoment c P y q/y) +
        (∫ y in Ioi b, (planeSmoothedMoment c P y q-planeSmoothedMoment c 1 y q)/y) -
        (∫ y in Ioc 1 b, planeSmoothedMoment c 1 y q/y) -
        (A*Real.log (P/A) - 2*(∫ s in Ioc 1 P, planeA q s/s))| ≤ K*(1+A) := by
  obtain ⟨hp,hn'⟩ := plane_axis_rays h hz hn e he (w:E) ht
  have hq : Continuous (fun p => T p 0) :=
    ht.continuous.comp (continuous_id'.prodMk continuous_const)
  have hm := plane_trace_mono ht
  obtain ⟨_,_,ha⟩ := plane_moment_scales hm hq hp hn'
  obtain ⟨D,hD,h1⟩ := plane_combined_height h hc hd hz hn e he w hw ht hc'
  obtain ⟨B,hB,h2⟩ := plane_fixed_balance hm hq hp hn' hc'
  refine ⟨D+B,by positivity,?_⟩
  filter_upwards [ha,h1,h2] with P hA hL hR
  dsimp only at hL ⊢
  have hb := mul_pos hB hA.1
  rw [abs_le] at hL hR ⊢
  constructor <;> linarith only [hL,hR,hb,hD]
end P21481
