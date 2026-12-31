import P21481.DistancePenalty
import P21481.CompactDistanceConvex
import P21481.WeightedVarianceOfSmoothCompact
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem distancePenalty_smooth (A : Set E) (n : ℕ) :
    ContDiff ℝ (⊤ : ENat) (distancePenalty μ A n) :=
  contDiff_const.mul (smoothAverage_infty μ (continuous_infDist_pt A) (barrierScale_pos n).ne')

theorem distancePenalty_convex {A : Set E} (ha : IsCompact A) (hc : Convex ℝ A)
    (hn : A.Nonempty) (n : ℕ) : ConvexOn ℝ univ (distancePenalty μ A n) :=
  (smoothAverage_convex μ (compact_distance_convex ha hc hn) (barrierScale n)).smul
    (by positivity : 0 ≤ (n:ℝ)+1)

theorem distancePenalty_lipschitz (A : Set E) (n : ℕ) :
    ∃ K, LipschitzWith K (distancePenalty μ A n) :=
  by
    refine ⟨⟨(n:ℝ)+1,by positivity⟩,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    have h := (mollified_lipschitz μ (lipschitz_infDist_pt A) (barrierScale n)).dist_le_mul x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at h
    unfold distancePenalty
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)+1)

theorem distancePenalty_factor {A : Set E} (ha : IsClosed A) (hn : A.Nonempty) (x : E) :
    Tendsto (fun n => Real.exp (-distancePenalty μ A n x)) atTop
      (𝓝 (A.indicator (fun _ => (1:ℝ)) x)) := by
  have he : Tendsto (fun n => distancePenalty μ A n x - ((n:ℝ)+1) * infDist x A)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => abs_nonneg _) (fun n => distancePenalty_error μ A n x)
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    simp only [infDist_zero_of_mem hx,mul_zero,sub_zero] at he
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp he.neg
  rw [indicator_of_notMem hx]
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)+1) * infDist x A) atTop atTop :=
    Tendsto.atTop_mul_const ((ha.notMem_iff_infDist_pos hn).mp hx)
      (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
        tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun n => distancePenalty μ A n x) atTop atTop := by
    simpa only [sub_add_cancel] using he.add_atTop hi
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr ht)

end P21481
