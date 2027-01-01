import P21481.PlaneChartPowers
import P21481.PlaneInverseBound
open Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_chart_inverse_bound {V : Submodule ℝ E} (h : PlaneGrowthData f V)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (e : V) (he : ‖e‖ = 1) (w : Vᗮ) (hw : ‖w‖ = 1)
    {T : ℝ → ℝ → ℝ} (ht : PlaneCoordinates (f ∘ planeChart (e:E) (w:E))
      (planeGradient f (e:E) (w:E) (e:E)) (planeGradient f (e:E) (w:E) (w:E)) T) :
    ∃ K ≥ (0:ℝ), ∀ p v, |T p v| ≤ K*(1+|p|+|v|)^2 := by
  have ha (u : V) (hu : ‖u‖ = 1) :
      Tendsto (fun r : ℝ => f (r • (u:E))/sphereMaximum f r) atTop (𝓝 1) := by
    have h1 := h.2.2.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (u:E))
    rw [V.orthogonalProjectionOnto_mem_subspace_eq_self,hu,Real.one_rpow] at h1
    exact h1
  have hp := ha e he
  have hm := plane_maximum_positive (fun r : ℝ => hn (r • (e:E))) hp
  obtain ⟨D,hD,hv⟩ := plane_chart_powers h.2.2.2 hc hd (e:E) he w hw 8 (by decide)
  refine plane_inverse_bound (M := sphereMaximum f) ?_ (fun x => hn _) hm h.2.1 ?_ ?_ ht hD hv
  · simp [planeChart,hz]
  · simpa [planeChart] using hp
  · simpa [planeChart,smul_neg,neg_smul] using ha (-e) (by simpa using he)
end P21481
