import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

omit [FiniteDimensional ℝ E] in
theorem quadratic_of_linear_support {u : E → ℝ} (h0 : u 0 = 0)
    {a : ℝ} (hs : ∀ x, a • x ∈ slopes univ u x) :
    ∀ x, u x = a * ‖x‖^2 / 2 := by
  let g := fun x => u x - a * ‖x‖^2 / 2
  have h (x y : E) : g y - g x ≤ (a/2) * ‖y-x‖^2 := by
    have ht := hs y x (mem_univ _)
    rw [real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq] at ht
    unfold g
    rw [norm_sub_sq_real]
    linarith
  have aux (n : ℕ) (x y : E) : g y - g x ≤ ((1/2:ℝ)^n) * (a/2) * ‖y-x‖^2 := by
    induction n generalizing x y with
    | zero => simpa using h x y
    | succ n ih =>
      let z := (1/2:ℝ) • (x+y)
      have h1 := ih x z
      have h2 := ih z y
      rw [show z-x = (1/2:ℝ) • (y-x) by unfold z; module,
        norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h1
      rw [show y-z = (1/2:ℝ) • (y-x) by unfold z; module,
        norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h2
      rw [pow_succ]
      linarith
  have hle (x y : E) : g y ≤ g x := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (a/2)).mul_const (‖y-x‖^2)
    have hh := ge_of_tendsto ht (Eventually.of_forall fun n => aux n x y)
    simpa using hh
  intro x
  have heq := le_antisymm (hle 0 x) (hle x 0)
  simpa [g,h0,sub_eq_zero] using heq

end P21481
