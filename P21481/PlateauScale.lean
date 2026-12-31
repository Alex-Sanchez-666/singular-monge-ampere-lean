import P21481.FullRankScale
import P21481.FullRankVolumeLimit
import P21481.FullRankDomination
import P21481.HigherRankScale
import P21481.DyadicGauge
import P21481.GaugePowerLevels
import P21481.ProjectedBallOfScalar
import P21481.PhysicalLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- In full rank the same subsequence already has a positive scalar scale limit. -/
theorem plateau_scale (μ : Measure E) [μ.IsAddHaarMeasure]
    (L D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hr : LinearMap.range Q.toLinearMap = ⊤) (hd : 1 < Module.finrank ℝ E)
    {t l : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hl : ∀ i, 0 < l i)
    (he : ∀ i x, D i x = (l i)⁻¹ • L i x)
    (hq : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    {m : ℝ} (hm : 0 < m)
    (hb : Tendsto (fun i => (ENNReal.ofReal (t i / l i) * angularMoment μ
      (D i:E →ₗ[ℝ] E)).toReal / volumeFactor (L i)) atTop (𝓝 m)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun i => l i / t i ^ ((Module.finrank ℝ E:ℝ)+1)⁻¹)
      atTop (𝓝 c) := by
  have hk : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap) := by
    rw [hr,finrank_top]
    exact hd
  have hdom := full_rank_domination _ Q hr hq
  obtain ⟨ha,hs⟩ := higher_rank_scale μ L D Q hq hk hdom
    (s := fun i => t i / l i) (fun i => div_pos (ht i) (hl i)) hm hb
  obtain ⟨hp,hv⟩ := full_rank_volume_limit L hl Q hr
    (hq.congr' (Eventually.of_forall fun i => ContinuousLinearMap.ext (he i)))
  exact full_rank_scale ht hl (fun i => volumeFactor_pos (L i)) _ ha hp hs hv

end P21481
