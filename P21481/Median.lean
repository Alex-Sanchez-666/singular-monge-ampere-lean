import P21481.Neighborhood
import P21481.Transport
import P21481.Central
open MeasureTheory Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Q : E → E} {u : E → ℝ}

/-- Local density bounds in their measure-comparison formulation. -/
def BoundedNearMedian (μ P : Measure E) (u : E → ℝ) : Prop :=
  ∃ (O : Set E) (c C : ℝ), IsOpen O ∧ slopes (ball 0 1) u 0 ⊆ O ∧
    0 < c ∧ c ≤ C ∧ ∀ A, MeasurableSet A → A ⊆ O →
      ENNReal.ofReal c * μ A ≤ P A ∧ P A ≤ ENNReal.ofReal C * μ A

theorem local_transport_comparison (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hQ : Measurable Q) (hac : (rankLaw μ).map Q ≪ μ)
    (hsel : ∀ᵐ x ∂rankLaw μ, Q x ∈ slopes (ball 0 1) u x)
    (hb : BoundedNearMedian μ ((rankLaw μ).map Q) u) :
    ComparableMA μ (ball 0 1) u := by
  obtain ⟨O,c,C,hO,hK,hc0,hcC,hden⟩ := hb
  obtain ⟨r,hr,hr1,hrO⟩ := slopes_in_open hc hO hK
  have hC := hc0.trans_le hcC
  refine ⟨C⁻¹,c⁻¹,r,inv_pos.mpr hC,(by simpa using one_div_le_one_div_of_le hc0 hcC),hr,ball_subset_ball hr1.le,?_⟩
  intro A hsub hA
  have hO' : slopeImage (ball 0 1) u A ⊆ O := by
    rintro y ⟨x,hx,hy⟩
    exact hrO ⟨x,(show ‖x‖ < r by simpa using hsub hx).le,hy⟩
  obtain ⟨lo,hi⟩ := local_measure_comparison_all_sets hO.measurableSet hden hO'
  rw [transport_inverse hc hQ hac hsel hA (hsub.trans (ball_subset_ball hr1.le))] at lo hi
  constructor
  · refine (mul_le_mul_of_nonneg_left hi (show 0 ≤ ENNReal.ofReal C⁻¹ from bot_le)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hC.ne',
      ENNReal.ofReal_one,one_mul]
  · have h := mul_le_mul_of_nonneg_left lo (show 0 ≤ ENNReal.ofReal c⁻¹ from bot_le)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc0.ne',
      ENNReal.ofReal_one,one_mul] at h

theorem median_singleton [Nontrivial E] (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hQ : Measurable Q) (hac : (rankLaw μ).map Q ≪ μ)
    (hsel : ∀ᵐ x ∂rankLaw μ, Q x ∈ slopes (ball 0 1) u x)
    (hb : BoundedNearMedian μ ((rankLaw μ).map Q) u) :
    ∃ m, slopes (ball 0 1) u 0 = {m} :=
  (central_differentiability isOpen_ball hc
    (local_transport_comparison hc hQ hac hsel hb)).imp fun _ h => h.1
end P21481
