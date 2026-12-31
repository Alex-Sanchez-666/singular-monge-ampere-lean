import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481

/-- The common normalizer cancels even if its limit is unknown. -/
theorem dyadic_limit_values (P : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (F : ℝ → ℝ)
    (hl : ∀ v > 0, Tendsto (fun i => P i v / s i) atTop (𝓝 (F v)))
    (hd : ∀ n : ℤ, Tendsto (fun i => P i (2 ^ n) / P i 1) atTop (𝓝 1)) :
    ∀ n : ℤ, F (2 ^ n) = F 1 := by
  intro n
  have h := (hd n).mul (hl 1 one_pos)
  rw [one_mul] at h
  refine tendsto_nhds_unique (hl _ (by positivity)) (h.congr' ?_)
  filter_upwards [(hd n).eventually (Ioi_mem_nhds one_pos)] with i hi
  have hn : P i 1 ≠ 0 := by
    intro hz
    change 0 < P i (2 ^ n) / P i 1 at hi
    simp [hz] at hi
  rw [← mul_div_assoc, div_mul_cancel₀ _ hn]

end P21481
