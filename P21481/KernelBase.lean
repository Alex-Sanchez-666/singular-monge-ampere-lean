import P21481.EdgeJet
import Mathlib.Analysis.InnerProductSpace.Calculus
open scoped RealInnerProductSpace
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

noncomputable def kernelBase (x : E) := 2 + ‖x‖^2

omit [FiniteDimensional ℝ E] in
theorem kernelBase_smooth : ContDiff ℝ ∞ (kernelBase (E:=E)) :=
  contDiff_const.add (contDiff_norm_sq ℝ)

omit [FiniteDimensional ℝ E] in
theorem kernelBase_jet (W : Set E) :
    LineJet W kernelBase (fun x v => 2*⟪x,v⟫) (fun _ v => 2*‖v‖^2) := by
  intro x v t _
  have hv : HasDerivAt (fun s : ℝ => x+s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  refine ⟨hv.norm_sq.const_add 2,?_⟩
  simpa [real_inner_self_eq_norm_sq] using
    (hv.inner ℝ (hasDerivAt_const t v)).const_mul 2
end P21481
