import P21481.ForwardBallUpper
import P21481.SupportFraction
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem no_forward_support (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {e y : E} (he : ‖e‖ = 1) (hs : e ∈ slopes univ (dualBall u) y)
    {a : ℝ} (ha : 0 < a) : y+a • e ∉ closure X := by
  intro hz
  obtain ⟨C,δ,hC,hδ,H⟩ := forward_ball_upper (μ:=μ) hc he hs ha
  obtain ⟨c,hc0,F⟩ := support_ball_lower ho hX hz ha hlaw hb
  let r := min (min δ 1) (c/C) / 2
  have ht := lt_min (lt_min hδ zero_lt_one) (div_pos hc0 hC)
  have hr : 0 < r := half_pos ht
  have hh : r < min δ 1 := (half_lt_self ht).trans_le (min_le_left _ _)
  have hl : r < c/C := (half_lt_self ht).trans_le (min_le_right _ _)
  have h := (F r hr (hh.le.trans (min_le_right _ _))).trans
    (H r hr (hh.le.trans (min_le_left _ _)))
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
    pow_succ,mul_comm (r^Module.finrank ℝ E),← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 (pow_pos hr _)
  linarith [(lt_div_iff₀ hC).mp hl]
end P21481
