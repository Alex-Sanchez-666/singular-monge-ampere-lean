import P21481.PlaneMiddleIntegral
import P21481.PlaneTailIntegral
import P21481.PlaneLogInterval
import P21481.PlaneHeightSum
import P21481.PlaneNearProfile
open MeasureTheory Set Filter
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_combined_height {V : Submodule ℝ E} (h : PlaneGrowthData f V)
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
        A*Real.log (P/A)| ≤ K*A := by
  obtain ⟨hp,hn'⟩ := plane_axis_rays h hz hn e he (w:E) ht
  have hq : Continuous (fun p => T p 0) :=
    ht.continuous.comp (continuous_id'.prodMk continuous_const)
  have hm := plane_trace_mono ht
  obtain ⟨_,_,ha⟩ := plane_moment_scales hm hq hp hn'
  obtain ⟨D,hD,hN⟩ := plane_near_profile h hc hd hz hn e he w hw ht hc' _ rfl
  obtain ⟨B,hB,hM⟩ := plane_middle_integral hm hq hp hn'
  obtain ⟨C,hC,hR⟩ := plane_tail_integral hm hq hp hn'
  refine ⟨D+B+C+|Real.log (4*c)|,by positivity,?_⟩
  filter_upwards [ha,hN,hM,hR,eventually_ge_atTop 1,eventually_ge_atTop ((4*c)^2)]
    with P hA h1 h2 h3 hP h4
  obtain ⟨hh,_,hr⟩ := plane_split_height hc' hP h4
  have hb : planeSplitHeight P ≤ planeCrossHeight c P :=
    (le_div_iff₀ (by positivity : 0 < 4*c)).mpr (by linarith only [(Real.sqrt_le_iff.mp hr).2])
  have hmid := plane_log_interval hh hb (h2 c hc').1 (h2 c hc').2
  apply plane_height_sum (zero_lt_one.trans_le hP) hh hc' hA.1 h1.2 hmid.2
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (by
    simpa only [Real.norm_eq_abs] using (h3 c hc').2)
end P21481
