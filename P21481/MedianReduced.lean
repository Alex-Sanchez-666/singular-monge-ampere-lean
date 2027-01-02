import P21481.ContactSumProof
import P21481.ZeroComparisonProof
import P21481.MedianTangent
import P21481.MedianContrast
import P21481.MedianOscillation
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem median_tangent_proved
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    {u p : E → ℝ} {X : Set E} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (ho : IsOpen X) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    {b : ℝ} (hb' : 0 < b)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a : ι → ℝ} (ha : Tendsto a l (𝓝[>] 0)) :
    let R := (1/(b*μ.real (ball (0:E) 1)))^((d:ℝ)⁻¹)
    let m := gradient u 0
    let W := MedianWeakStar μ X p m b (fun i => (a i)^((d:ℝ)⁻¹)) l
    let Q := TendstoLocallyUniformly (fun i => medianZoom d u (a i)) (medianProfile d R) l
    (W ↔ Q) ∧ ((W ∨ Q) →
      m ∈ X ∧ gradient (dualBall u) '' X = ball (0:E) 1 ∧
      Tendsto (fun i => hausdorffDist
        ((fun y => ((a i)^((d:ℝ)⁻¹))⁻¹ • (y-m)) ''
          slopeRegion (slopes (ball 0 1) u) (a i)) (closedBall 0 R)) l (𝓝 0) ∧
      ∀ g : E → ℝ, Continuous g → ∀ C : ℝ, (∀ x, ‖g x‖ ≤ C) →
        Tendsto (fun i => ∫ y, g y ∂medianConditional d u ((rankLaw μ).map (gradient u)) (a i)) l
          (𝓝 (∫ y, g y ∂ProbabilityTheory.cond μ (closedBall 0 R)))) := by
  exact median_tangent dir (alexandrov_zero_comparison_proved μ) reg sch modulus spec
    ae be alex bl bm' bm hc hlaw hx hfull hp hn ho hz hb (contact_sum_proved hc hx) hd he hb' ha

theorem median_tangent_relative_proved
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    {u p : E → ℝ} {X : Set E} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (ho : IsOpen X) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    {b : ℝ} (hb' : 0 < b)
    (hv : RelativeLebesgueValue μ X p (gradient u 0) b) :
    let R := (1/(b*μ.real (ball (0:E) 1)))^((d:ℝ)⁻¹)
    let m := gradient u 0
    TendstoLocallyUniformly (medianZoom d u) (medianProfile d R) (𝓝[>] 0) ∧
    m ∈ X ∧ gradient (dualBall u) '' X = ball (0:E) 1 ∧
    Tendsto (fun a : ℝ => hausdorffDist
      ((fun y => (a^((d:ℝ)⁻¹))⁻¹ • (y-m)) ''
        slopeRegion (slopes (ball 0 1) u) a) (closedBall 0 R)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ g : E → ℝ, Continuous g → ∀ C : ℝ, (∀ x, ‖g x‖ ≤ C) →
      Tendsto (fun a => ∫ y, g y ∂medianConditional d u ((rankLaw μ).map (gradient u)) a)
        (𝓝[>] 0) (𝓝 (∫ y, g y ∂ProbabilityTheory.cond μ (closedBall 0 R))) := by
  exact median_tangent_relative dir (alexandrov_zero_comparison_proved μ) reg sch modulus spec
    ae be alex bl bm' bm hc hlaw hx hfull hp hn ho hz hb (contact_sum_proved hc hx) hd he hb' hv

theorem median_oscillation_proved
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    {u p : E → ℝ} {X : Set E} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (ho : IsOpen X) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hosc : liminf (fun r => ⨅ b : ℝ, medianMeanError μ X p (gradient u 0) b r)
      (𝓝[>] 0) = 0) :
    gradient (dualBall u) '' X = ball (0:E) 1 := by
  exact median_oscillation dir (alexandrov_zero_comparison_proved μ) reg sch modulus spec
    ae be alex bl bm' bm hc hlaw hx hfull hp hn ho hz hb (contact_sum_proved hc hx) hd he hosc

theorem median_contrast_proved
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (ma : EntireAlexandrovMeasure μ) (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let ω := μ.real (ball (0:E) 1)
    ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ (u p : E → ℝ) (X : Set E),
      ConvexOn ℝ (ball (0:E) 1) u →
      (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)) →
      IsOpen X → Convex ℝ X → (∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X) →
      AEMeasurable p μ → (∀ᵐ y ∂μ, 0 ≤ p y) →
      (∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) →
      ∀ V ∈ 𝓝 (gradient u 0), ∀ b > (0:ℝ), ∀ δ ∈ Icc (0:ℝ) e,
      (∀ᵐ y ∂μ, y ∈ X ∩ V → 1-δ ≤ p y / b ∧ p y / b ≤ 1+δ) →
      gradient u 0 ∈ X ∧ gradient (dualBall u) '' X = ball (0:E) 1 ∧
      limsup (fun a : ℝ => sSup ((fun x => ‖((b*ω/a)^((d:ℝ)⁻¹)) •
        (gradient u (a • x) - gradient u 0) - x‖) '' sphere (0:E) 1)) (𝓝[>] 0) ≤ C*δ := by
  intro d ω
  obtain ⟨e,he,C,hC,h⟩ := median_contrast dir (alexandrov_zero_comparison_proved μ) reg sch modulus spec
    ae be alex bl bm' bm ma hd
  refine ⟨e,he,C,hC,?_⟩
  intro u p X hc hlaw ho hx hfull hp hn hb
  exact h u p X hc hlaw ho hx hfull hp hn hb (contact_sum_proved hc hx)
end P21481
