import P21481.VolumeFactor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
open Filter Topology
namespace P21481

theorem john_variation_bound {R : ℝ} {d : ℕ}
    (h : ∀ t : ℝ, 0 < t → t < 1/2 → 1+t*R ≤ (1+t+t^2)^d) : R ≤ d := by
  have hi := hasDerivAt_id' (0:ℝ)
  have hd : HasDerivAt (fun t : ℝ => (1+t+t^2)^d) (d:ℝ) 0 := by
    simpa using! (((hi.const_add 1).add (hi.pow 2)).pow d)
  have ht := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (a:=(0:ℝ)))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht hu
  change 0 < t at ht
  simp only [zero_add,add_zero,zero_pow (by decide : 2 ≠ 0),one_pow,smul_eq_mul]
  apply (le_inv_mul_iff₀ ht).mpr
  linarith [h t ht hu]
end P21481
