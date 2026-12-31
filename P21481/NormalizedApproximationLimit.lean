import P21481.LocalHessianCompact
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem normalized_approximation_limit {a ε f g : ℕ → ℝ} {w z C : ℝ}
    (ha : ∀ i, 0 < a i) (hε : Tendsto (fun i => ε i / a i) atTop (𝓝 0))
    (he : ∀ i, |f i - g i| ≤ C * ε i)
    (hf : Tendsto (fun i => (f i - w)/a i) atTop (𝓝 z)) :
    Tendsto (fun i => (a i)⁻¹ * (g i - w)) atTop (𝓝 z) := by
  have ht : Tendsto (fun i => C * (ε i / a i)) atTop (𝓝 0) := by
    simpa using hε.const_mul C
  have hh : Tendsto (fun i => (f i - g i)/a i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => abs_nonneg _) ?_
    intro i
    dsimp only
    rw [abs_div,abs_of_pos (ha i),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (he i) (ha i).le
  have h := hf.sub hh
  rw [sub_zero] at h
  apply h.congr
  intro i
  ring

end P21481
