import P21481.SchauderFrozen
import P21481.HessianKernelDerivative
import P21481.LocalHessian
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

/-- Joint continuity in the inverse matrix and the spatial argument. -/
theorem schFamily_hessian {F : (E →L[ℝ] E) → E → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry F)) :
    Continuous (fun p : (E →L[ℝ] E) × E => fderiv ℝ (gradient (F p.1)) p.2) := by
  let G := fun p : (E →L[ℝ] E) × E => F p.1
  have hG : ContDiff ℝ 2 (Function.uncurry G) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hd : ContDiff ℝ 1 (fun p : (E →L[ℝ] E) × E => fderiv ℝ (F p.1) p.2) :=
    hG.fderiv contDiff_snd (by norm_num)
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : ContDiff ℝ 1 (fun p : (E →L[ℝ] E) × E => gradient (F p.1) p.2) :=
    L.contDiff.comp hd
  let H := fun p : (E →L[ℝ] E) × E => gradient (F p.1)
  have hH : ContDiff ℝ 1 (Function.uncurry H) :=
    hg.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (hH.fderiv (n:=0) contDiff_snd (by norm_num)).continuous

theorem schFamily_bound {F : (E →L[ℝ] E) → E → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry F)) (R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ B : E →L[ℝ] E, ‖B‖ ≤ R → ∀ v : E, ‖v‖ ≤ 1 →
      ‖fderiv ℝ (gradient (F B)) v‖ ≤ M := by
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:E →L[ℝ] E) R).prod
    (isCompact_closedBall (0:E) 1)).exists_bound_of_continuousOn
      (schFamily_hessian hf).continuousOn
  refine ⟨|M|+1,by positivity,fun B hb v hv => ?_⟩
  exact (hM (B,v) ⟨by simpa using hb,by simpa using hv⟩).trans
    ((le_abs_self _).trans (by linarith))

end P21481
