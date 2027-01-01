import P21481.MedianProfileBall
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem median_profile_dilate {d : ℕ} (hd : 0 < d) (R : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    medianProfile d R ((s^d) • x) = medianProfile d (R*s) x := by
  by_cases hx : x = 0
  · simp [hx,medianProfile]
  have hn := norm_pos_iff.mpr hx
  rw [medianProfile,medianProfile,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) hn.le,Real.rpow_sub (by positivity : 0 < s^d),
    Real.pow_rpow_inv_natCast hs.le hd.ne',Real.rpow_one,smul_smul]
  congr 1
  field_simp
end P21481
