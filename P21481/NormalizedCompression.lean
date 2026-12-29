import P21481.PhysicalCompression
import P21481.TransportShear
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The volume inequality and norm contraction on a normalized comparison
set imply the power comparison, with both Jacobians accounted for. -/
theorem normalized_compression (T L S : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    (hp : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    {G : Set E} (ho : IsOpen G) (hg : G.Nonempty) (hz : (0:E) ∉ G)
    (hb : Bornology.IsBounded (T '' G))
    {q : ℝ} (hq : 0 < q) (hs : ∀ x ∈ G, ‖T (S x)‖ ≤ q*‖T x‖)
    {D : Set E} {u : E → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hl : ENNReal.ofReal c * singularRadialMeasure μ (T '' (S '' G)) ≤
      μ (slopeImage D u (T '' (S '' G))))
    (hu : μ (slopeImage D u (T '' G)) ≤ ENNReal.ofReal C * singularRadialMeasure μ (T '' G))
    (hv : ENNReal.ofReal (volumeFactor S) *
      μ (slopeImage (T ⁻¹' D) (fun z => u (T z)/t) (S '' G)) ≤
      μ (slopeImage (T ⁻¹' D) (fun z => u (T z)/t) G)) :
    c * volumeFactor S ^ 2 * q ^ (1-(Module.finrank ℝ E:ℝ)) ≤ C := by
  obtain ⟨A,hA,he,hT⟩ := transport_shear T S G
  rw [← hA]
  refine physical_compression μ A (G:=T '' G) (T.toContinuousLinearEquiv.toHomeomorph.isOpenMap G ho)
    (hg.image T) ?_ hb hq ?_ hc hC ?_ hu ?_
  · rintro ⟨x,hx,h⟩
    exact hz ((T.injective (h.trans (map_zero T).symm)) ▸ hx)
  · rintro _ ⟨x,hx,rfl⟩
    rw [hT]
    exact hs x hx
  · rwa [he]
  rw [hA,he,slope_volume_transform μ T L ht hp,slope_volume_transform μ T L ht hp,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left hv bot_le
end P21481
