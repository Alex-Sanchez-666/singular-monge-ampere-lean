import P21481.ModelRadialMass
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


omit [FiniteDimensional ℝ E] in
theorem radial_model_origin {d : ℕ} (hd : 0 < d) (ω : ℝ) {p : E}
    (hp : p ∈ slopes univ (modelRadial d ω) 0) : p = 0 := by
  let q := (d:ℝ)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have ht : Tendsto (fun t : ℝ => t ^ q) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => t ^ q) 0 :=
      continuousAt_id.rpow_const (Or.inr hq.le)
    simpa [Real.zero_rpow hq.ne'] using hc.continuousWithinAt (s:=Ioi 0) |>.tendsto
  have hz : modelRadial d ω (0:E) = 0 := by
    simp [modelRadial,Real.zero_rpow (show (1:ℝ)+(d:ℝ)⁻¹ ≠ 0 by positivity)]
  have hh : ‖p‖^2 ≤ 0 := by
    have h := ht.mul_const (modelRadial d ω p)
    rw [zero_mul] at h
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have ht0 : 0 < t := ht'
    have hy := hp (t • p) (mem_univ _)
    rw [hz,zero_add,sub_zero,real_inner_smul_right,real_inner_self_eq_norm_sq] at hy
    apply le_of_mul_le_mul_left _ ht0
    refine hy.trans_eq ?_
    simp only [modelRadial,norm_smul,Real.norm_of_nonneg ht0.le,
      Real.mul_rpow ht0.le (norm_nonneg p),q]
    rw [Real.rpow_add ht0,Real.rpow_one]
    ring
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg p])

end P21481
