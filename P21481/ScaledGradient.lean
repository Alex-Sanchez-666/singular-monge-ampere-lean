import Mathlib.Tactic.Module
import P21481.RegularPart
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
open scoped RealInnerProductSpace
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

noncomputable def scaledGradientModel (l : ℕ) (b : ℝ) (R P q : E → ℝ) (x : E × ℝ) :=
  x.2 • (gradient R x.1 - edgeTail l b x.2 • gradient P x.1) +
    (P x.1*(1/2)*(q x.1)^(b-1)) • gradient q x.1

theorem scaledGradient_eq {l : ℕ} (hl : 2 ≤ l) (b : ℝ) {R P q f : E → ℝ}
    (hR : DifferentiableAt ℝ R w) (hP : DifferentiableAt ℝ P w)
    (hq : DifferentiableAt ℝ q w) (hw : q w ∈ Ioo (0:ℝ) 1)
    (he : ∀ᶠ z in 𝓝 w, f z = R z - P z*edgeTail l b ((1-q z)^((l:ℝ)⁻¹))) :
    scaledGradientModel l b R P q (w,(1-q w)^((l:ℝ)⁻¹)) =
      (1-q w)^((l:ℝ)⁻¹) • gradient f w := by
  let t := (1-q w)^((l:ℝ)⁻¹)
  let d := -(1/2)*(q w)^(b-1)*(1-q w)^(-(l:ℝ)⁻¹)
  have hc := (edgeTail_deriv hl hw b).comp_hasFDerivAt w hq.hasGradientAt.hasFDerivAt
  have hd : HasGradientAt f (gradient R w -
      (edgeTail l b t • gradient P w + (P w*d) • gradient q w)) w := by
    have hh := (hR.hasGradientAt.hasFDerivAt.sub (hP.hasGradientAt.hasFDerivAt.mul hc))
    apply (hh.congr_of_eventuallyEq he).congr_fderiv
    ext1 v
    simp [t,d]
    ring
  rw [hd.gradient]
  have ht : t*d = -(1/2)*(q w)^(b-1) := by
    unfold d t
    rw [Real.rpow_neg (sub_pos.mpr hw.2).le,mul_left_comm,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (sub_pos.mpr hw.2) _).ne',mul_one]
  change t • (gradient R w - edgeTail l b t • gradient P w) + _ = t • _
  rw [show t • (gradient R w - (edgeTail l b t • gradient P w + (P w*d) • gradient q w)) =
      t • (gradient R w - edgeTail l b t • gradient P w) - (P w*(t*d)) • gradient q w by module,
    ht]
  module
end P21481
