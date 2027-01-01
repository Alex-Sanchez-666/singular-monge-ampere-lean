import P21481.ParallelSlice
import P21481.AxisSplitting
import P21481.FiberHaar
import P21481.ProjectedBallBetween
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem slice_mass_lower (V : Submodule ℝ E) (κ : Measure Vᗮ) [κ.IsAddHaarMeasure]
    {K : Set E} (hc : Convex ℝ K) {r : ℝ}
    (hp : closedBall 0 r ⊆ V.orthogonalProjectionOnto '' K)
    (z : V) (hz : z ∈ closedBall 0 (r/2)) :
    ENNReal.ofReal ((1/2:ℝ)^Module.finrank ℝ Vᗮ) * κ (parallelSlice V K 0) ≤
      κ (parallelSlice V K z) := by
  have hw : (2:ℝ) • z ∈ V.orthogonalProjectionOnto '' K := by
    apply hp
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [mem_closedBall_zero_iff.mp hz]
  have h := slice_mass_mix V κ hc 0 _ hw (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simpa only [smul_zero,zero_add,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] using h

theorem slice_mass_upper (V : Submodule ℝ E) (κ : Measure Vᗮ) [κ.IsAddHaarMeasure]
    {K : Set E} (hc : Convex ℝ K) {c R : ℝ} (h : 0 < c)
    (hp : closedBall 0 (c*R) ⊆ V.orthogonalProjectionOnto '' K)
    (z : V) (hz : z ∈ closedBall 0 R) :
    ENNReal.ofReal ((c/(1+c))^Module.finrank ℝ Vᗮ) * κ (parallelSlice V K z) ≤
      κ (parallelSlice V K 0) := by
  have hw : (-c) • z ∈ V.orthogonalProjectionOnto '' K := by
    apply hp
    rw [mem_closedBall_zero_iff,norm_smul,norm_neg,Real.norm_of_nonneg h.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) h.le
  have ha := slice_mass_mix V κ hc z _ hw (by positivity : 0 ≤ c/(1+c))
    (by positivity : 0 ≤ 1/(1+c)) (by rw [← add_div,add_comm c,div_self (by positivity)])
  rwa [smul_smul,← add_smul,show c/(1+c)+1/(1+c)* -c = 0 by rw [div_mul_eq_mul_div,← add_div,one_mul,add_neg_cancel,zero_div],zero_smul] at ha

end P21481
