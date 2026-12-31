import P21481.IntrinsicChart
import P21481.ProjectedViewLaw
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ProjectedViewLaw.intrinsic [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Q : E →L[ℝ] E} {m : ℝ} {ρ : Measure E} (h : ProjectedViewLaw μ Q m ρ)
    (hk : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap))
    (ν : Measure (LinearMap.range Q.toLinearMap)) [ν.IsAddHaarMeasure] :
    let W := LinearMap.range Q.toLinearMap
    ∃ (T : W ≃ₗ[ℝ] W) (c : ℝ≥0∞), 0 < c ∧ c ≠ ∞ ∧
      (LinearMap.adjoint Q.toLinearMap = Q.toLinearMap → ∀ w : W, (T w : E) = Q w) ∧
      ρ = c • (singularRadialMeasure ν).map (fun w : W => (T w : E)) := by
  rcases h with ⟨h₁,_⟩ | ⟨_,hp,he⟩
  · omega
  let P := (singularRadialMeasure μ).map Q
  let a := ENNReal.ofReal (m / (P (ball 0 1)).toReal)
  have ha : 0 < a := ENNReal.ofReal_pos.mpr hp
  obtain ⟨T,c,hc,ht,hs,hT⟩ := intrinsic_chart μ Q hk ν
  refine ⟨T,a*c,ENNReal.mul_pos ha.ne' hc.ne',ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht,hs,?_⟩
  change ρ = a • P at he
  rw [he,show P = _ from hT,smul_smul]
end P21481
