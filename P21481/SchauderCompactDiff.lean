import P21481.SchauderRadiusBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {x : E} {r R : ℝ}

theorem schHessian_neighborhood {u : E → ℝ} (hr : 0 < r)
    (hu : ∀ w ∈ closedBall x r, ContDiffAt ℝ 2 u w) :
    ∃ R > r, ContinuousOn (fderiv ℝ (gradient u)) (closedBall x R) := by
  let U := {w | ContDiffAt ℝ 2 u w}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun w hw =>
    (show ContDiffAt ℝ 2 u w from hw).eventually (by norm_num)
  obtain ⟨δ,hδ,hs⟩ := (isCompact_closedBall x r).exists_cthickening_subset_open ho
    (show closedBall x r ⊆ U from fun w hw => hu w hw)
  rw [cthickening_closedBall hδ.le hr.le] at hs
  exact ⟨δ+r,by linarith,fun w hw =>
    ((gradient_c_one (hs hw)).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- On a fixed compact support, joint continuity gives a single integrable
majorant for the local parameter derivatives. -/
theorem schCompact_diff {F G : ℝ → E → E →L[ℝ] E} (hr : 0 < r) (hR : r < R)
    (hf : ∀ t ∈ Icc (r/2) R, ContinuousOn (F t) (closedBall x R))
    (hg : ContinuousOn (Function.uncurry G) (Icc (r/2) R ×ˢ closedBall x R))
    (hz : ∀ t ∈ Icc (r/2) R, ∀ w ∉ closedBall x R, F t w = 0 ∧ G t w = 0)
    (hd : ∀ w t, t ∈ Icc (r/2) R → HasDerivAt (fun s => F s w) (G t w) t) :
    HasDerivAt (fun s => ∫ w, F s w ∂μ) (∫ w, G r w ∂μ) r := by
  have hs : Icc (r/2) R ∈ 𝓝 r := Icc_mem_nhds (by linarith) hR
  have hm := mem_of_mem_nhds hs
  have hi (t) (ht : t ∈ Icc (r/2) R) : Integrable (F t) μ :=
    schSupported_integrable μ (hf t ht) (fun w hw => (hz t ht w hw).1)
  have hc : ContinuousOn (G r) (closedBall x R) :=
    hg.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hw => ⟨hm,hw⟩)
  have hj := schSupported_integrable μ hc (fun w hw => (hz r hm w hw).2)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall x R)).exists_bound_of_continuousOn hg
  have hb : Integrable ((closedBall x R).indicator (fun _ => M)) μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) hs
    (Eventually.mono hs fun t ht => (hi t ht).aestronglyMeasurable)
    (hi r hm) hj.aestronglyMeasurable ?_ hb (Eventually.of_forall hd)).2
  refine Eventually.of_forall fun w t ht => ?_
  by_cases hw : w ∈ closedBall x R
  · rw [indicator_of_mem hw]
    exact hM (t,w) ⟨ht,hw⟩
  · rw [indicator_of_notMem hw,(hz t ht w hw).2,norm_zero]

end P21481
