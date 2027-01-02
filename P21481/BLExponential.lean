import P21481.PLPower
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481


theorem bl_exp_lower {a : ℝ} (ha : a < 1/2) :
    ∀ᶠ x : ℝ in 𝓝 0, 1 + x + a * x^2 ≤ Real.exp x := by
  filter_upwards [(Real.exp_sub_sum_range_succ_isLittleO_pow 2).bound (sub_pos.mpr ha)] with x hx
  simp only [Real.norm_eq_abs,abs_pow, sq_abs] at hx
  norm_num [Finset.sum_range_succ,Nat.factorial] at hx
  linarith [(abs_le.mp hx).1]

theorem bl_exp_upper {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    Real.exp x ≤ 1 + x * Real.exp y := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) hx]

theorem bl_uniform_exp_lower {a B : ℝ} (ha : a < 1/2) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ u : ℝ, |u| ≤ B →
      1 + t*u + a*t^2*u^2 ≤ Real.exp (t*u) := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (bl_exp_lower ha)
  have ht : Tendsto (fun t : ℝ => |t| * B) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_abs.tendsto (0:ℝ)).mul_const B)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with t ht u hu
  have hlt : dist (t*u) 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) ht
  have hh := h hlt
  linarith

end P21481
