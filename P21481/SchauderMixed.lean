import P21481.SchauderFrozenAverage
import P21481.SmoothPlus
open scoped ContDiff
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {x : E} {r : ℝ} {f g : E → ℝ}

theorem schMixed_symm (hf : ContDiffAt ℝ 2 f x) (a b : E) :
    kernelD a (kernelD b f) x = kernelD b (kernelD a f) x := by
  rw [← schHessian_entry hf,← schHessian_entry hf,real_inner_comm]
  exact local_hessian_symm hf a b

omit [FiniteDimensional ℝ E] in
theorem schMixed_smooth (hf : ContDiff ℝ 3 f) (a : E) :
    ContDiff ℝ 2 (kernelD a f) :=
  (hf.fderiv_right (m:=2) (by norm_num)).clm_apply contDiff_const

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem schMixed_exchange (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ closedBall x r)
    (hg : ∀ w ∈ closedBall x r, ContDiffAt ℝ 1 g w) (a b : E) :
    (∫ w, kernelD a f w * kernelD b g w ∂μ) =
     ∫ w, kernelD b f w * kernelD a g w ∂μ := by
  rw [schLocal_ibp μ (kernelD_smooth hf a) ((kernelD_support a f).trans hs) hg b,
    schLocal_ibp μ (kernelD_smooth hf b) ((kernelD_support b f).trans hs) hg a]
  simp_rw [fun w => schMixed_symm (hf.contDiffAt (x:=w)) a b]

theorem schMixed_twice (hf : ContDiff ℝ 3 f) (hs : tsupport f ⊆ closedBall x r)
    (hg : ∀ w ∈ closedBall x r, ContDiffAt ℝ 2 g w) (a b i j : E) :
    (∫ w, kernelD j (kernelD i f) w * kernelD b (kernelD a g) w ∂μ) =
     ∫ w, kernelD b (kernelD a f) w * kernelD j (kernelD i g) w ∂μ := by
  have hd (v : E) : ∀ w ∈ closedBall x r, ContDiffAt ℝ 1 (kernelD v g) w :=
    fun w hw => ((hg w hw).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  rw [schMixed_exchange μ (schMixed_smooth hf i) ((kernelD_support i f).trans hs) (hd a) j b]
  refine Eq.trans ?_ ((schMixed_exchange μ (schMixed_smooth hf b)
    ((kernelD_support b f).trans hs) (hd j) i a).trans ?_)
  · apply integral_congr_ae
    filter_upwards with w
    rw [schMixed_symm (hf.contDiffAt.of_le (by norm_num) : ContDiffAt ℝ 2 f w) b i]
    by_cases hw : w ∈ closedBall x r
    · rw [schMixed_symm (hg w hw) j a]
    · have hz : w ∉ tsupport (kernelD i (kernelD b f)) :=
        fun h => hw (hs (kernelD_support b f (kernelD_support i _ h)))
      rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]
  · apply integral_congr_ae
    filter_upwards with w
    rw [schMixed_symm (hf.contDiffAt.of_le (by norm_num) : ContDiffAt ℝ 2 f w) a b]
    by_cases hw : w ∈ closedBall x r
    · rw [schMixed_symm (hg w hw) i j]
    · have hz : w ∉ tsupport (kernelD b (kernelD a f)) :=
        fun h => hw (hs (kernelD_support a f (kernelD_support b _ h)))
      rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]

end P21481
