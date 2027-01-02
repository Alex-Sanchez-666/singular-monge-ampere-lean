import P21481.SchauderMetric
import P21481.UnitMollifier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def schCut : ContDiffBump (0:ℝ) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

noncomputable def schQuad (c : ℝ) (B : E →L[ℝ] E) (v : E) := c * ⟪B v,v⟫

noncomputable def schProfile (c : ℝ) (B : E →L[ℝ] E) (v : E) :=
  schCut (schQuad c B v)

variable {a K c : ℝ} {B : E →L[ℝ] E}

theorem schProfile_smooth (c : ℝ) (B : E →L[ℝ] E) :
    ContDiff ℝ 2 (schProfile c B) :=
  schCut.contDiff.comp (contDiff_const.mul (B.contDiff.inner ℝ contDiff_id))

theorem schProfile_zero (hl : ∀ v, ‖v‖ ^ 2 ≤ schQuad c B v)
    {v : E} (hv : 1 ≤ ‖v‖) : schProfile c B v = 0 := by
  apply schCut.zero_of_le_dist
  rw [Real.dist_eq,sub_zero]
  change 1 ≤ _
  exact (show 1 ≤ ‖v‖ ^ 2 by nlinarith).trans ((hl v).trans (le_abs_self _))

theorem schProfile_one (ha : 0 < a) (hk : 0 < K)
    (hl : ∀ v, ‖v‖ ^ 2 ≤ schQuad (K^2/a) B v)
    (hu : ∀ v, ⟪B v,v⟫ ≤ ‖v‖ ^ 2 / a)
    {v : E} (hv : ‖v‖ ≤ a/(2*K)) : schProfile (K^2/a) B v = 1 := by
  apply schCut.one_of_mem_closedBall
  rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg ((sq_nonneg _).trans (hl v))]
  change K^2/a * ⟪B v,v⟫ ≤ 1/2
  calc
    _ ≤ K^2/a * ((a/(2*K))^2 / a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hu v).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hv _) ha.le)
    _ = 1/4 := by field_simp; norm_num
    _ ≤ _ := by norm_num

end P21481
