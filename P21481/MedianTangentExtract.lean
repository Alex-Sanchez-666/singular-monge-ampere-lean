import P21481.MedianTangentCompactness
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


theorem median_tangent_extract
    {u p : E → ℝ} {X : Set E} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (ho : IsOpen X) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    {b : ℝ} {F : Ultrafilter ℝ} (hF : (F : Filter ℝ) ≤ 𝓝[>] 0)
    (hw : MedianWeakStar μ X p (gradient u 0) b id F) :
    let v := normalized u (gradient u 0)
    let D := ball (0:E) 1
    ∃ U : E → ℝ, (∀ z, Tendsto (fun s => tangentScale d s v z) (F : Filter ℝ) (𝓝 (U z))) ∧
      ConvexOn ℝ univ U ∧ (∀ z, 0 ≤ U z) ∧
      (∃ L > (0:ℝ), ∀ z, U z ≤ L*‖z‖^(1+1/(d:ℝ))) ∧
      ∀ A : Set E, IsCompact A →
        Tendsto (fun s => μ.real (slopeImage (tangentDomain d s D) (tangentScale d s v) A))
          (F : Filter ℝ) (𝓝 (μ.real (slopeImage univ U A))) ∧
        (singularRadialMeasure μ).real A = b * μ.real (slopeImage univ U A) := by
  intro v D
  let m := gradient u 0
  have h0 : (0:E) ∈ D := mem_ball_self one_pos
  have hd' : 0 < d := by omega
  obtain ⟨U,ht,hU,hpos,hg,ha⟩ := median_tangent_compactness hc hlaw hx hfull hb hd he hF
  refine ⟨U,ht,hU,hpos,hg,?_⟩
  intro A hk
  obtain ⟨hvol,M,hM⟩ := ha A hk
  refine ⟨hvol,?_⟩
  have htr := (median_scaled_transport hc hlaw hx hfull hp hn m he hk).filter_mono hF
  refine median_image_mass ho hx hp hz hb F (show Tendsto id (F : Filter ℝ) (𝓝[>] 0) from hF)
    hw ht ?_ hk hM (compact_entire_slope_image hk hU)
    (htr.mono fun _ h => ⟨h.1,h.2.1⟩) hvol (htr.mono fun _ h => h.2.2)
  intro z
  exact ((tangent_eventually hd' (isCompact_singleton (x:=z)) (isOpen_ball.mem_nhds h0)).mono
    (fun _ h => h z (mem_singleton _))).filter_mono hF
end P21481
