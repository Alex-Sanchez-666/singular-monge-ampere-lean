import P21481.IntrinsicViewLaw
import P21481.IntrinsicAngularLaw
import P21481.TwoPoleAngularLaw
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ProjectedViewLaw.angular [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Q : E →L[ℝ] E} {m : ℝ} {ρ : Measure E} (h : ProjectedViewLaw μ Q m ρ)
    (hQ : ‖Q‖ = 1) (hm : 0 < m) :
    ∃ α : Measure E, AngularRepresentation (LinearMap.range Q.toLinearMap) ρ α := by
  by_cases hk : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap)
  · let W := LinearMap.range Q.toLinearMap
    let : Nontrivial W := Module.finrank_pos_iff.mp
      (by omega : 0 < Module.finrank ℝ (LinearMap.range Q.toLinearMap))
    obtain ⟨T,c,hc,ht,_,hρ⟩ := h.intrinsic hk (Measure.addHaar : Measure W)
    rw [hρ]
    exact intrinsic_angular_law W Measure.addHaar T hc ht
  rcases h with ⟨_,e,he,hq,rfl⟩ | ⟨hk',_⟩
  · exact two_pole_angular_law Q hQ he hq hm
  exact (hk hk').elim

end P21481
