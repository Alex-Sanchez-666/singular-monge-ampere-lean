import P21481.SlopeCore
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith

/-! Almost-everywhere uniqueness of inverse ranks from the Lipschitz dual potential. -/
namespace P21481
open MeasureTheory Metric Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a differentiability point every supporting slope is the derivative. -/
theorem slope_fderiv_eq {v : E → ℝ} {y x : E}
    (hv : DifferentiableAt ℝ v y) (hx : x ∈ slopes Set.univ v y) :
    fderiv ℝ v y = innerSL ℝ x := by
  have hmin : IsLocalMin (fun z => v z - ⟪x, z⟫) y := by
    apply Filter.Eventually.of_forall
    intro z
    have h := hx z (mem_univ z)
    simp only [inner_sub_right] at h
    linarith
  have hd : HasFDerivAt (fun z => v z - ⟪x, z⟫)
      (fderiv ℝ v y - innerSL ℝ x) y :=
    hv.hasFDerivAt.sub (innerSL ℝ x).hasFDerivAt
  exact sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero hd)

/-- Differentiability makes the supporting-slope relation single-valued. -/
theorem slopes_unique_of_differentiable {v : E → ℝ} {y x z : E}
    (hv : DifferentiableAt ℝ v y)
    (hx : x ∈ slopes Set.univ v y) (hz : z ∈ slopes Set.univ v y) : z = x :=
  innerSL_inj.mp ((slope_fderiv_eq hv hz).symm.trans (slope_fderiv_eq hv hx))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Absolute continuity transfers the exceptional set in Rademacher's theorem.
An inverse supporting relation then determines a unique rank almost everywhere. -/
theorem ae_unique_rank (μ : Measure E) [μ.IsAddHaarMeasure] {P : Measure E}
    (hac : P ≪ μ) {u v : E → ℝ} (hv : LipschitzWith 1 v)
    (hinv : ∀ x ∈ ball (0 : E) 1, ∀ y ∈ slopes (ball 0 1) u x,
      x ∈ slopes Set.univ v y) :
    ∀ᵐ y ∂P, ∀ x ∈ ball (0 : E) 1,
      y ∈ slopes (ball 0 1) u x → ∀ z ∈ ball (0 : E) 1,
        y ∈ slopes (ball 0 1) u z → z = x := by
  have hdiff : ∀ᵐ y ∂μ, DifferentiableAt ℝ v y := hv.ae_differentiableAt
  filter_upwards [hac.ae_le hdiff] with y hy
  intro x hx hxy z hz hzy
  exact slopes_unique_of_differentiable hy (hinv x hx y hxy) (hinv z hz y hzy)

end P21481
