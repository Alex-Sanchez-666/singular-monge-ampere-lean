import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}

/-- First and second derivatives on the line through x in direction v. -/
def LineJet (W : Set E) (f : E → ℝ) (p q : E → E → ℝ) : Prop :=
  ∀ x v : E, ∀ t : ℝ, x+t • v ∈ W →
    HasDerivAt (fun s : ℝ => f (x+s • v)) (p (x+t • v) v) t ∧
    HasDerivAt (fun s : ℝ => p (x+s • v) v) (q (x+t • v) v) t

noncomputable def lineFirst (f : E → ℝ) (x v : E) := fderiv ℝ f x v
noncomputable def lineSecond (f : E → ℝ) (x v : E) := fderiv ℝ (fderiv ℝ f) x v v

theorem smooth_line_jet (ho : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) :
    LineJet W f (lineFirst f) (lineSecond f) := by
  intro x v t ht
  have hv : HasDerivAt (fun s : ℝ => x+s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  obtain ⟨hg,hg'⟩ := (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf
  have ha := (hg.differentiableAt (ho.mem_nhds ht)).hasFDerivAt
  have hb := ((hg'.differentiableOn (by simp)).differentiableAt (ho.mem_nhds ht)).hasFDerivAt
  refine ⟨ha.comp_hasDerivAt_of_eq t hv rfl,?_⟩
  have h := (hb.comp_hasDerivAt_of_eq t hv rfl).clm_apply (hasDerivAt_const t v)
  simpa [lineFirst,lineSecond,Function.comp_def] using h
end P21481
