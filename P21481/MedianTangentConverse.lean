import P21481.MedianDensityTests
import P21481.MedianDensityChange
import P21481.MedianRootScale
import P21481.MedianTangentGeometry
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

variable {u p : E → ℝ} {X : Set E}

theorem median_tangent_converse {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a : ι → ℝ} (ha : Tendsto a l (𝓝[>] 0)) {b : ℝ} (hb' : 0 < b)
    (hl : TendstoLocallyUniformly (fun i => medianZoom d u (a i))
      (medianProfile d ((1/(b*μ.real (ball 0 1)))^((d:ℝ)⁻¹))) l) :
    gradient u 0 ∈ X ∧ ∀ f : E → ℝ, Integrable f μ → HasCompactSupport f →
      Tendsto (fun i => ∫ x,
        (p (gradient u 0+(a i)^((d:ℝ)⁻¹) • x) -
          X.indicator (fun _ => b) (gradient u 0+(a i)^((d:ℝ)⁻¹) • x)) * f x ∂μ)
        l (𝓝 0) := by
  have hw : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  have hr : 0 < (1/(b*μ.real (ball (0:E) 1)))^((d:ℝ)⁻¹) := by positivity
  have hi := (median_tangent_geometry hd he hc hlaw ho hX hfull hb rock ha hr hl).1
  refine ⟨hi,?_⟩
  intro f hf hk
  have hd' : 0 < d := by omega
  apply median_density_tests (ho.mem_nhds hi) hp hb (median_root_scale ha hd') hb' _ hf hk
  intro g hg hg'
  obtain ⟨_,_,_,hs,_⟩ := median_scale_convex_support hd he hc hlaw hX hfull hb
  have ht := median_vague_limit he hlaw (fun _ hx =>
    quantile_singleton hc hlaw ho hX hfull hb rock hs hx) ha hr hl g hg hg'
  rw [median_density_coefficient hb' hw hd'] at ht
  apply ht.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin] with i hi'
  exact median_density_change he hp hn (gradient u 0) hi' g
end P21481
