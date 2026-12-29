import P21481.RadialCompression
import P21481.TransportShear
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem pole_mass {d : ℕ} (hd : Module.finrank ℝ E = d) (hd' : 1 ≤ d)
    (T S : E ≃ₗ[ℝ] E) {G : Set E} (ho : IsOpen G) (hz : (0:E) ∉ G)
    {a : ℝ} (ha : 0 < a) (hv : volumeFactor S = a^(d-1))
    (hc : ∀ x ∈ G, ‖T (S x)‖ ≤ 2*a*‖T x‖) :
    ENNReal.ofReal ((2:ℝ)^(1-(d:ℝ))) * singularRadialMeasure μ (T '' G) ≤
      singularRadialMeasure μ (T '' (S '' G)) := by
  obtain ⟨A,hA,he,hT⟩ := transport_shear T S G
  have hz' : (0:E) ∉ T '' G := by
    rintro ⟨x,hx,h⟩
    exact hz ((T.injective (h.trans (map_zero T).symm)) ▸ hx)
  have H := radial_compression μ A (G:=T '' G)
    (T.toContinuousLinearEquiv.toHomeomorph.isOpenMap G ho).measurableSet hz'
    (show 0 < 2*a by positivity) (by
      rintro _ ⟨x,hx,rfl⟩
      rw [hT]
      exact hc x hx)
  have hpow : a^(d-1) * (2*a)^(1-(d:ℝ)) = (2:ℝ)^(1-(d:ℝ)) := by
    rw [Real.mul_rpow (by norm_num) ha.le,mul_left_comm,← Real.rpow_natCast,
      ← Real.rpow_add ha,Nat.cast_sub hd',Nat.cast_one,show (d:ℝ)-1+(1-d) = 0 by ring,
      Real.rpow_zero,mul_one]
  rwa [he,hA,hv,hd,← mul_assoc,← ENNReal.ofReal_mul (by positivity),hpow] at H
end P21481
