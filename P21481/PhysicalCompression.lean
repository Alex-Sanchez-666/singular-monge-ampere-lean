import P21481.CompressionFactors
import P21481.RadialOpen
open Set Metric MeasureTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem physical_compression (S : E ≃ₗ[ℝ] E) {G : Set E}
    (ho : IsOpen G) (hg : G.Nonempty) (hz : (0:E) ∉ G) (hb : Bornology.IsBounded G)
    {q : ℝ} (hq : 0 < q) (hs : ∀ x ∈ G, ‖S x‖ ≤ q*‖x‖)
    {D : Set E} {u : E → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hl : ENNReal.ofReal c * singularRadialMeasure μ (S '' G) ≤ μ (slopeImage D u (S '' G)))
    (hu : μ (slopeImage D u G) ≤ ENNReal.ofReal C * singularRadialMeasure μ G)
    (hv : ENNReal.ofReal (volumeFactor S) * μ (slopeImage D u (S '' G)) ≤
      μ (slopeImage D u G)) :
    c * volumeFactor S ^ 2 * q ^ (1-(Module.finrank ℝ E:ℝ)) ≤ C := by
  obtain ⟨hm,hf⟩ := radial_open_finite μ ho hg hz hb
  exact compression_factors hc hC (volumeFactor_pos S) (Real.rpow_pos_of_pos hq _)
    hm hf hl hu hv (radial_compression μ S ho.measurableSet hz hq hs)
end P21481
