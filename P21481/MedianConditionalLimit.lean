import P21481.MedianRankCondition
import P21481.MedianProfileLaw
import P21481.MedianTestLimit
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

variable {u : E → ℝ} {P : Measure E}

/-- Distribution of observations relative to the median at scale a, conditional on the central region. -/
noncomputable def medianConditional (d : ℕ) (u : E → ℝ) (P : Measure E) (a : ℝ) :=
  (ProbabilityTheory.cond P (slopeRegion (slopes (ball 0 1) u) a)).map
    (fun y => (a^((d:ℝ)⁻¹))⁻¹ • (y - gradient u 0))

theorem median_conditional_map (d : ℕ) (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = P) (hac : P ≪ μ)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    medianConditional d u P a = (rankLaw μ).map (medianZoom d u a) := by
  have h := (gradient_region_law hc hlaw hac ha ha').2.2
  have hm : Measurable (fun y => (a^((d:ℝ)⁻¹))⁻¹ • (y - gradient u 0)) :=
    (measurable_id.sub measurable_const).const_smul _
  rw [medianConditional,← h,← median_rank_condition μ ha ha',
    Measure.map_map (gradient_measurable _) (measurable_const_smul a),
    Measure.map_map hm ((gradient_measurable _).comp (measurable_const_smul a))]
  rfl

theorem median_conditional_limit {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = P) (hac : P ≪ μ)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) {R : ℝ} (hr : 0 < R)
    (hl : TendstoLocallyUniformly (fun i => medianZoom d u (a i)) (medianProfile d R) l)
    (g : E → ℝ) (hg : Continuous g) {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun i => ∫ y, g y ∂medianConditional d u P (a i)) l
      (𝓝 (∫ y, g y ∂ProbabilityTheory.cond μ (closedBall 0 R))) := by
  have ht := median_test_limit μ hl g hg hb
  rw [median_profile_law μ hd hr] at ht
  apply ht.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin,
    (tendsto_nhds_of_tendsto_nhdsWithin ha).eventually (gt_mem_nhds zero_lt_one)] with i h1 h2
  rw [median_conditional_map d hc hlaw hac h1 h2]
end P21481
