import P21481.RadialCompression
import P21481.TransportShear
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem cap_transport (hd : Module.finrank ℝ E = d)
    (T S : E ≃ₗ[ℝ] E) {G B : Set E} (ho : IsOpen G) (hz : (0:E) ∉ G)
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (hv : a ≤ volumeFactor S)
    (hc : ∀ x ∈ G, ‖T (S x)‖ ≤ C*‖T x‖) (hs : MapsTo S G B) :
    ENNReal.ofReal (a*C^(1-(d:ℝ))) * singularRadialMeasure μ (T '' G) ≤
      singularRadialMeasure μ (T '' B) := by
  obtain ⟨A,hA,he,hT⟩ := transport_shear T S G
  have hz' : (0:E) ∉ T '' G := by
    rintro ⟨x,hx,h⟩
    exact hz ((T.injective (h.trans (map_zero T).symm)) ▸ hx)
  have H := radial_compression μ A (G:=T '' G)
    (T.toContinuousLinearEquiv.toHomeomorph.isOpenMap G ho).measurableSet hz' hC (by
      rintro _ ⟨x,hx,rfl⟩
      rw [hT]
      exact hc x hx)
  rw [he,hA,hd] at H
  rw [ENNReal.ofReal_mul ha.le,mul_assoc]
  exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hv) bot_le).trans
    (H.trans (measure_mono (image_mono hs.image_subset)))
end P21481
