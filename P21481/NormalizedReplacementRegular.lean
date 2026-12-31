import P21481.NormalizedBoundary
import P21481.AlexandrovInteriorHalf
import P21481.HalfHolderOnSmallBall
import P21481.NormalizedReplacementEquation
open MeasureTheory Set Metric
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem normalized_replacement_regular (μ : Measure E) [μ.IsAddHaarMeasure]
    (reg : AlexandrovInteriorHalf μ) (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    ∃ C > (0:ℝ), ∀ (S B : Set E) (v : E → ℝ) (L : E ≃ₗ[ℝ] E) (x : E),
      IsOpen S → IsOpen B → S ⊆ B → ZeroBoundaryConvex S v →
      (∀ y ∈ S, ‖y‖ ∈ Ioo (1/2:ℝ) 2) →
      ball (0:E) 1 ⊆ (fun y => L (y-x)) '' S →
      (fun y => L (y-x)) '' S ⊆ ball (0:E) (3/2) →
      (∀ A ⊆ S, MeasurableSet A → μ (slopeImage S v A) = μ (slopeImage B W A)) →
      let t := (volumeFactor L.symm ^ 2) ^ ((d:ℝ)⁻¹)
      InteriorHalfEstimate (fun z => v (x + L.symm z) / t) C := by
  intro d W
  obtain ⟨a,ha,b,hb,M,hM,h⟩ := normalized_replacement_equation μ hd
  obtain ⟨C,hC,hreg⟩ := reg a b (M*2) ha hb (by positivity)
  refine ⟨C,hC,?_⟩
  intro S B v L x hs ho hi hv hr h1 h2 hm t
  obtain ⟨hu,hl,he⟩ := h S B v L x ho hi hr h1 hm
  have ht : 0 < t := by
    have := volumeFactor_pos L.symm
    unfold t
    positivity
  obtain ⟨hop,hv'⟩ := normalized_boundary hs hv L x ht
  have hd' : (2:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (show 2 ≤ Module.finrank ℝ E by omega)
  exact hreg _ _ _ hop h1 (h2.trans (ball_subset_ball (by linarith))) hv' hu
    (half_holder_on_small_ball h2 hM hl) he

end P21481
