import P21481.ConvexHessianNonneg
import P21481.SmoothSlopeImage
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem local_hessian_nonneg {D : Set E} {V : E → ℝ} (ho : IsOpen D) (hc : ConvexOn ℝ D V)
    (hd : ∀ z ∈ D, ContDiffAt ℝ 2 V z) {x : E} (hx : x ∈ D) (v : E) :
    0 ≤ ⟪fderiv ℝ (gradient V) x v,v⟫ := by
  have hg := gradient_c_one (hd x hx)
  have hs (y : E) (hy : y ∈ D) := gradient_slope ho hc hy ((hd y hy).differentiableAt (by norm_num))
  have ht := (((hg.differentiableAt one_ne_zero).hasFDerivAt).hasLineDerivAt v).tendsto_slope_zero_right
  have hl : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have ht : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using (ht.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto (ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v)))
  filter_upwards [self_mem_nhdsWithin,hl.eventually (ho.mem_nhds hx)] with t h hy
  change 0 < t at h
  have h1 := hs x hx (x + t • v) hy
  have h2 := hs (x + t • v) hy x hx
  rw [add_sub_cancel_left,real_inner_smul_right] at h1
  rw [← neg_sub,add_sub_cancel_left,inner_neg_right,real_inner_smul_right] at h2
  simp only [real_inner_smul_left,inner_sub_left]
  apply mul_nonneg (inv_nonneg.mpr h.le)
  apply nonneg_of_mul_nonneg_right _ h
  linarith only [h1,h2]

end P21481
