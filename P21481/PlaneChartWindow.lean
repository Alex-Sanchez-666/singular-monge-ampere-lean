import P21481.PlaneChartInverseBound
import P21481.PlaneVerticalWindow
open Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_chart_window {V : Submodule ℝ E} (h : PlaneGrowthData f V)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (e : V) (he : ‖e‖ = 1) (w : Vᗮ) (hw : ‖w‖ = 1)
    {T : ℝ → ℝ → ℝ} (ht : PlaneCoordinates (f ∘ planeChart (e:E) (w:E))
      (planeGradient f (e:E) (w:E) (e:E)) (planeGradient f (e:E) (w:E) (w:E)) T) :
    ∃ B ≥ (1:ℝ), ∀ P H A : ℝ, 1 ≤ P → 0 < H → 0 < A → 1 ≤ A^8*P → H^2 ≤ P^3 →
      ∀ t : ℝ, 1 ≤ t → ∀ p v : ℝ, |p| ≤ 2*(t*P) → |v| ≤ H →
        |planeGradient f (e:E) (w:E) (w:E) (T p v,v)| ≤ B*(A*P/Real.sqrt H)*t := by
  obtain ⟨K,hK,hi⟩ := plane_chart_inverse_bound h hc hd hz hn e he w hw ht
  obtain ⟨D,hD,hv⟩ := plane_chart_powers h.2.2.2 hc hd (e:E) he w hw 32 (by decide)
  exact ⟨1+D*(1+K)*16,le_add_of_nonneg_right (by positivity),
    fun _ _ _ hp hh ha hl hu => plane_vertical_window hD hK hv hi hp hh ha hl hu⟩
end P21481
