import P21481.ModelRadialMass
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import P21481.JacobianSmooth
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem local_injection_of_det {F : E → E} {x : E} (h : ContDiffAt ℝ 1 F x)
    (hd : (fderiv ℝ F x).det ≠ 0) :
    ∃ U ∈ 𝓝 x, InjOn F U := by
  let L := ((fderiv ℝ F x).toLinearMap.equivOfDetNeZero hd).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt F (L : E →L[ℝ] E) x := h.hasStrictFDerivAt (by simp)
  let e := hs.toOpenPartialHomeomorph F
  exact ⟨e.source,e.open_source.mem_nhds (hs.mem_toOpenPartialHomeomorph_source),e.injOn⟩

end P21481
