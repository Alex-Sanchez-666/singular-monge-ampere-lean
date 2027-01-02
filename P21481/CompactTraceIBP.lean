import P21481.KernelDirectionalDerivative
import P21481.PolarLaplacian
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem kernel_twice {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v x : E) :
    kernelD v (kernelD v f) x = lineSecond f x v := by
  have h := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hh := (h.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ))).fderiv
  unfold kernelD lineSecond
  rw [hh]
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {f g : E → ℝ}

theorem compact_second_ibp (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hk : HasCompactSupport f) (v : E) :
    (∫ x, lineSecond f x v * g x ∂μ) = ∫ x, f x * lineSecond g x v ∂μ := by
  simp_rw [← kernel_twice hf, ← kernel_twice hg]
  rw [kernel_ibp μ (kernelD_smooth hf v) (hg.of_le (by norm_num)) (hk.fderiv_apply ℝ v) v,
    kernel_ibp μ (hf.of_le (by norm_num)) (kernelD_smooth hg v) hk v,neg_neg]

theorem compact_trace_ibp (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hk : HasCompactSupport f) :
    let b := stdOrthonormalBasis ℝ E
    (∫ x, (∑ i, lineSecond f x (b i)) * g x ∂μ) =
      ∫ x, f x * (∑ i, lineSecond g x (b i)) ∂μ := by
  intro b
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum,integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => compact_second_ibp μ hf hg hk (b i)
  · intro i _
    simp_rw [← kernel_twice hg]
    exact (hf.continuous.mul (kernelD_continuous (kernelD_smooth hg _) _)).integrable_of_hasCompactSupport
      (hk.mul_right)
  · intro i _
    simp_rw [← kernel_twice hf]
    exact ((kernelD_continuous (kernelD_smooth hf _) _).mul hg.continuous).integrable_of_hasCompactSupport
      (((hk.fderiv_apply ℝ _).fderiv_apply ℝ _).mul_right)
end P21481
