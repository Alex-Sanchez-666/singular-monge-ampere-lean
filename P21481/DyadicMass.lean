import P21481.Radial
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] in
theorem dyadic_mass_finite (ν : Measure E) (A : Set E) (M : ℝ≥0∞) (hM : M ≠ ∞)
    (hb : ν (ball 0 1) ≠ ∞)
    (hs : ∀ n : ℕ, ν (A ∩ {x | (2:ℝ)^n ≤ ‖x‖ ∧ ‖x‖ ≤ 2^n * 2}) ≤
      M * (ENNReal.ofReal (1/2)) ^ n) : ν A ≠ ∞ := by
  let S := fun n : ℕ => A ∩ {x | (2:ℝ)^n ≤ ‖x‖ ∧ ‖x‖ ≤ 2^n * 2}
  have h : A ⊆ ball 0 1 ∪ ⋃ n, S n := by
    intro x hx
    by_cases hx' : ‖x‖ < 1
    · exact Or.inl (mem_ball_zero_iff.mpr hx')
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (le_of_not_gt hx') (by norm_num : (1:ℝ) < 2)
    rw [pow_succ] at hn'
    exact Or.inr (mem_iUnion.mpr ⟨n,hx,hn,hn'.le⟩)
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hb,?_⟩)
    ((measure_mono h).trans (measure_union_le _ _))
  refine ne_top_of_le_ne_top ?_ ((measure_iUnion_le S).trans (ENNReal.tsum_le_tsum hs))
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top hM (ENNReal.inv_ne_top.mpr
    (tsub_pos_of_lt (by norm_num : ENNReal.ofReal (1/2) < 1)).ne')
end P21481
