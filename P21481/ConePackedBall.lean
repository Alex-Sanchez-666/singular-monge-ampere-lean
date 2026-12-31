import P21481.HeightLimit
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cone_packed_ball {K : Set E} (hc : Convex ℝ K) {z x : E} {r : ℝ}
    (hi : ball z r ⊆ K) (hz : z ∈ K) (hx : x ∈ K)
    {t : ℝ} (ht : 0 ≤ t) (ht' : 2*t ≤ 1) :
    ball (z + t • (x-z)) (r/2) ⊆ K := by
  intro y hy
  let u := y - (z + t • (x-z))
  have hu : z + (2:ℝ) • u ∈ K := by
    apply hi
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [mem_ball,dist_eq_norm] at hy
    unfold u
    linarith
  have he := hc hz hx (sub_nonneg.mpr ht') (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht)
    (by ring : 1-2*t+2*t = 1)
  have hh := hc hu he (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  convert hh using 1
  unfold u
  module

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem packed_ball_disjoint (z u : E) (r : ℝ) (hr : 0 < r) (hu : ‖u‖ = r)
    {i j : ℕ} (h : i ≠ j) :
    Disjoint (ball (z + (i:ℝ) • u) (r/2)) (ball (z + (j:ℝ) • u) (r/2)) := by
  apply ball_disjoint_ball
  rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,hu]
  have he : 1 ≤ |(i:ℝ)-j| := by
    rcases lt_or_gt_of_ne h with hij | hij
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith [neg_le_abs ((i:ℝ)-j)]
    have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    linarith [le_abs_self ((i:ℝ)-j)]
  linarith [mul_le_mul_of_nonneg_right he hr.le]

end P21481
