import P21481.GradientTransport
import P21481.RadialBallLower
import P21481.RadiusComparison
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {m y z x : E} {s a r : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u p : E → ℝ}

theorem flat_slope_mass (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun x => ENNReal.ofReal (p x)))
    (hX : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (hr : 0 < r) (hr' : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ A ⊆ ball (0:E) r, MeasurableSet A →
      c * μ.real A ≤ μ.real (slopeImage (ball 0 1) u A) := by
  obtain ⟨b,hb',hl⟩ := radial_ball_lower μ
  obtain ⟨a,_,ha,_,hd⟩ := convex_comparison_radius hc (gradient_measurable u)
    (gradient_selection μ hc) hlaw hX hfull hb r hr hr'
  refine ⟨a*b,mul_pos ha hb',?_⟩
  intro A hA hm
  have hs : slopeImage (ball 0 1) u A ⊆ slopeRegion (slopes (ball 0 1) u) r := by
    rintro y ⟨x,hx,hy⟩
    exact ⟨x,(mem_ball_zero_iff.mp (hA hx)).le,hy⟩
  have hn := ne_top_of_le_ne_top (unitBall_slopeRegion_compact hc hr').measure_lt_top.ne
    (measure_mono (μ:=μ) hs)
  have he := (mul_le_mul_of_nonneg_left (hl A hm (hA.trans (ball_subset_ball hr'.le)))
    (show 0 ≤ ENNReal.ofReal a from bot_le)).trans (hd A hA hm).1
  have ht := ENNReal.toReal_mono hn he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal hb'.le,← mul_assoc] at ht
  exact ht
end P21481
