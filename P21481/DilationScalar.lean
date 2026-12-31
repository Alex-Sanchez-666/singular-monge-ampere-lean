import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem dilation_scalar (n d : ℕ) :
    (n:ℝ) * (1 - ((1 + (n:ℝ)⁻¹)^d)⁻¹) ≤ d := by
  let c := 1 + (n:ℝ)⁻¹
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hp : 0 < c := zero_lt_one.trans_le hc
  have hbase : (n:ℝ) * (1 - c⁻¹) ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    have he : c * (1 - c⁻¹) = (n:ℝ)⁻¹ := by
      rw [mul_sub,mul_one,mul_inv_cancel₀ hp.ne']
      unfold c
      ring
    have h := mul_le_mul_of_nonneg_left (show 1-c⁻¹ ≤ (n:ℝ)⁻¹ by
      rw [← he]
      exact le_mul_of_one_le_left (sub_nonneg.mpr (inv_le_one_of_one_le₀ hc)) hc)
      (Nat.cast_nonneg (α := ℝ) n)
    rwa [mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0)] at h
  change (n:ℝ) * (1 - (c^d)⁻¹) ≤ d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,mul_inv_rev,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (one_le_pow₀ hc (n := d)))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hc))
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

end P21481
