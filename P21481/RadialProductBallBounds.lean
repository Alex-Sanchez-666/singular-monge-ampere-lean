import P21481.FastSectionProduct
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem radial_product_ball_bounds (μ : Measure E) [μ.IsAddHaarMeasure]
    {c C : ℝ≥0∞} (hc : 0 < c) (hC : C ≠ ∞) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∀ (K : Set E) (r s : ℝ), 0 < r → 0 < s →
      ball (0:E) r ⊆ K → K ⊆ closedBall (0:E) s →
      c ≤ μ K * singularRadialMeasure μ K →
      μ K * singularRadialMeasure μ K ≤ C → a ≤ s ∧ r ≤ B := by
  let U := μ (closedBall (0:E) 1)
  let V := μ (ball (0:E) 1)
  let A := min 1 ((min c 1).toReal / (U.toReal + 1))
  let B := max 1 (C.toReal / V.toReal)
  have hV : 0 < V.toReal := ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne'
    measure_ball_ne_top
  have hct : min c 1 ≠ ∞ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)
  have hcp := ENNReal.toReal_pos (lt_min hc one_pos).ne' hct
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨A,hA,B,hB,?_⟩
  intro K r s hr hs hi ho h1 h2
  constructor
  · by_cases h : 1 ≤ s
    · exact (min_le_left _ _).trans h
    have hm : μ K ≤ U := measure_mono (ho.trans (closedBall_subset_closedBall (le_of_not_ge h)))
    have hn := measure_mono (μ:=singularRadialMeasure μ) ho
    rw [singularRadialMeasure_closedBall μ hs] at hn
    have hl : min c 1 ≤ U * ENNReal.ofReal s :=
      (min_le_left _ _).trans (h1.trans (mul_le_mul hm hn (by positivity) (by positivity)))
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (show U ≠ ∞ from (measure_closedBall_lt_top).ne) ENNReal.ofReal_ne_top) hl
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.le] at ht
    exact (min_le_right _ _).trans ((div_le_iff₀ (by positivity : 0 < U.toReal+1)).mpr
      (by linarith))
  by_cases h : r ≤ 1
  · exact h.trans (le_max_left _ _)
  have hm : V ≤ μ K := measure_mono ((ball_subset_ball (le_of_not_ge h)).trans hi)
  have hn := measure_mono (μ:=singularRadialMeasure μ) hi
  rw [singularRadialMeasure_ball μ hr] at hn
  have ht := ENNReal.toReal_mono hC
    ((mul_le_mul hm hn (by positivity) (by positivity)).trans h2)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le] at ht
  exact ((le_div_iff₀ hV).mpr (by linarith)).trans (le_max_right _ _)

end P21481
