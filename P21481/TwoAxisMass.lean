import P21481.SplitShortSections
import P21481.AxisStretch
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem two_axis_mass (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d)
    (T S : E ≃ₗ[ℝ] E) {G : Set E} (ho : MeasurableSet G) (hz : (0:E) ∉ G)
    {a : ℝ} (ha : 0 < a) (hv : volumeFactor S = a^(d-2))
    (hc : ∀ x ∈ G, ‖T (S x)‖ ≤ 2*a*‖T x‖) :
    ENNReal.ofReal ((2:ℝ)^(1-(d:ℝ))/a) * singularRadialMeasure μ (T '' G) ≤
      singularRadialMeasure μ (T '' (S '' G)) := by
  obtain ⟨A,hA,he,hT⟩ := transport_shear T S G
  have hz' : (0:E) ∉ T '' G := by
    rintro ⟨x,hx,h⟩
    exact hz ((T.injective (h.trans (map_zero T).symm)) ▸ hx)
  have H := radial_compression μ A (G:=T '' G)
    (T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr ho) hz'
    (show 0 < 2*a by positivity) (by
      rintro _ ⟨x,hx,rfl⟩
      rw [hT]
      exact hc x hx)
  have hpow : a^(d-2) * (2*a)^(1-(d:ℝ)) = (2:ℝ)^(1-(d:ℝ))/a := by
    rw [Real.mul_rpow (by norm_num) ha.le,mul_left_comm,← Real.rpow_natCast,
      ← Real.rpow_add ha,Nat.cast_sub hd',Nat.cast_ofNat,show (d:ℝ)-2+(1-d) = -1 by ring,
      Real.rpow_neg_one,div_eq_mul_inv]
  rwa [he,hA,hv,hd,← mul_assoc,← ENNReal.ofReal_mul (by positivity),hpow] at H

end P21481
