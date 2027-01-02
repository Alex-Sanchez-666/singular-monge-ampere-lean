import P21481.EntireMeasureProof
import P21481.MedianReduced
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem median_contrast_intrinsic
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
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
  exact median_contrast_proved dir reg sch modulus spec ae be alex bl bm' bm
    (entire_alexandrov_measure_proved μ) hd
end P21481
