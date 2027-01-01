import P21481.MedianCondScale
import P21481.MedianCondBall
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem median_rank_condition {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (rankLaw μ).map (fun x => a • x) =
      ProbabilityTheory.cond (rankLaw μ) (closedBall 0 a) := by
  let ν := singularRadialMeasure μ
  have h1 : ν (ball 0 1) = 1 := by
    rw [show ν = singularRadialMeasure μ from rfl,singularRadialMeasure_ball μ one_pos,ENNReal.ofReal_one]
  have he : ProbabilityTheory.cond ν (ball 0 1) = rankLaw μ := by
    rw [ProbabilityTheory.cond,h1,inv_one,one_smul]
    rfl
  have hsub : closedBall (0:E) a ⊆ ball 0 1 := closedBall_subset_ball ha'
  have h2 : ProbabilityTheory.cond (rankLaw μ) (closedBall 0 a) =
      ProbabilityTheory.cond ν (closedBall 0 a) := by
    rw [ProbabilityTheory.cond,rankLaw,Measure.restrict_apply measurableSet_closedBall,
      Measure.restrict_restrict measurableSet_closedBall,inter_eq_self_of_subset_left hsub]
    rfl
  rw [h2,median_cond_ball ν (singularRadialMeasure_sphere μ _ _),← he]
  exact median_cond_scale ν ha (by rw [h1]; simp) (by rw [h1]; simp)
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top (fun _ hs => radial_smul μ ha hs)
end P21481
