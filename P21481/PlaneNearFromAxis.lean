import P21481.PlaneNearFluxBalance
import P21481.PlaneChartWindow
import P21481.PlaneSplitHeight
open MeasureTheory Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_near_from_axis {V : Submodule ℝ E} (h : PlaneGrowthData f V)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (e : V) (he : ‖e‖ = 1) (w : Vᗮ) (hw : ‖w‖ = 1)
    {T : ℝ → ℝ → ℝ} (ht : PlaneCoordinates (f ∘ planeChart (e:E) (w:E))
      (planeGradient f (e:E) (w:E) (e:E)) (planeGradient f (e:E) (w:E) (w:E)) T)
    {c : ℝ} (hc' : 0 < c)
    (A : ℝ → ℝ) (heq : A = planeA (fun p => T p 0))
    (ha : ∀ᶠ P in atTop, 0 < A P)
    (hg : Tendsto (fun P => Real.log (A P)/Real.log P) atTop (𝓝 0))
    (hs : ∃ C : ℝ, ∀ᶠ P in atTop, ∀ p, |T p 0|/(P*A P) ≤
      C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P)) :
    ∃ K > (0:ℝ), ∀ᶠ P in atTop,
      Integrable (fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2 *
        planeNearFlux T z.1 z.2) ((volume.restrict (Ioc 0 (planeSplitHeight P))).prod volume) ∧
      |-(∫ y in Ioc 0 (planeSplitHeight P), ∫ p,
        deriv (fun x => planePhi c P x y) p * planeNearFlux T y p) -
        A P * Real.log (planeSplitHeight P/(P*A P))| ≤ K*A P := by
  obtain ⟨B,hB,hv⟩ := plane_chart_window h hc hd hz hn e he w hw ht
  obtain ⟨C,hC⟩ := hs
  let D := max B C
  have hD : 1 ≤ D := hB.trans (le_max_left _ _)
  have hd' := zero_lt_one.trans_le hD
  refine ⟨96*(1+D*(D+8))+44939136*D,by positivity,?_⟩
  filter_upwards [ha,hC,plane_moment_scale ha hg,eventually_ge_atTop 1,
    eventually_ge_atTop ((4*c)^2)] with P ha' hs' hscale hp hcp
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨hh,hpow,hr⟩ := plane_split_height hc' hp hcp
  have hl := (plane_low_scale hp hh hscale.1 hpow.le).1
  refine plane_near_flux_balance ht hc' hp' hD (congrFun heq P) ha' hscale.2 hr
    (Real.sqrt_le_iff.mpr ⟨hp'.le,hl⟩) ?_ ?_
  · intro p
    apply (hs' p).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right B C) (by positivity)) (by positivity)
  intro t ht' p v hb hy
  apply (hv P _ _ hp hh ha' hscale.1 hpow.le t ht' p v hb hy).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_left B C) (by positivity)) (zero_le_one.trans ht')
end P21481
