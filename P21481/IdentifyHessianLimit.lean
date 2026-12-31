import P21481.SmoothSlopeImage
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem identify_hessian_limit {D : Set E} (ho : IsOpen D)
    {u : ℕ → E → ℝ} {Z : E → ℝ} {G : E → E} {H : E → E →L[ℝ] E}
    (hu : ∀ i x, x ∈ D → ContDiffAt ℝ 2 (u i) x)
    (hz : ∀ x ∈ D, Tendsto (fun i => u i x) atTop (𝓝 (Z x)))
    (hg : TendstoUniformlyOn (fun i => gradient (u i)) G atTop D)
    (hh : TendstoUniformlyOn (fun i => fderiv ℝ (gradient (u i))) H atTop D)
    (hc : ContinuousOn H D) :
    ∀ x ∈ D, ContDiffAt ℝ 2 Z x ∧ fderiv ℝ (gradient Z) x = H x := by
  let L := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hf : TendstoUniformlyOn (fun i => fderiv ℝ (u i)) (L ∘ G) atTop D := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg ε hε] with i hi
    intro x hx
    change dist (InnerProductSpace.toDual ℝ E (G x)) (fderiv ℝ (u i) x) < ε
    rw [← toDual_gradient,dist_eq_norm,← map_sub,LinearIsometryEquiv.norm_map,← dist_eq_norm]
    exact hi x hx
  have hd (x : E) (hx : x ∈ D) : HasFDerivAt Z (L (G x)) x :=
    hasFDerivAt_of_tendstoUniformlyOn ho hf
      (fun i y hy => ((hu i y hy).differentiableAt (by norm_num)).hasFDerivAt) hz hx
  have ht (x : E) (hx : x ∈ D) : HasFDerivAt G (H x) x :=
    hasFDerivAt_of_tendstoUniformlyOn ho hh
      (fun i y hy => ((gradient_c_one (hu i y hy)).differentiableAt one_ne_zero).hasFDerivAt)
      (fun _ hy => hg.tendsto_at hy) hx
  have h1 : ContDiffOn ℝ 1 G D := by
    rw [show (1 : ℕ∞ω) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun x hx => (ht x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    rw [contDiffOn_zero]
    exact hc.congr fun x hx => (ht x hx).fderiv
  have h2 : ContDiffOn ℝ 2 Z D := by
    rw [show (2 : ℕ∞ω) = 1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (L.contDiff.comp_contDiffOn h1).congr fun x hx => (hd x hx).fderiv
  intro x hx
  have he : gradient Z =ᶠ[𝓝 x] G := by
    filter_upwards [ho.mem_nhds hx] with y hy
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient]
    exact (hd y hy).fderiv
  exact ⟨h2.contDiffAt (ho.mem_nhds hx),he.fderiv_eq.trans (ht x hx).fderiv⟩

end P21481
