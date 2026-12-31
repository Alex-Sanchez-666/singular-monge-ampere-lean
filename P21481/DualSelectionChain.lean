import P21481.SlopeSelectionDerivative
import P21481.DualRadius
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem dual_selection_chain {h F : E → ℝ} {Y : E → E} {d : ℕ}
    {x y : E} {A B : E →L[ℝ] E}
    (hh : 0 < h x) (hd : DifferentiableAt ℝ h x)
    (ha : SecondExpansion h x (Y x) A) (hb : SecondExpansion F x y B)
    (hs : ∀ z, Y z ∈ slopes univ h z)
    (ht : ∀ᶠ z in 𝓝 x, dualRadius d (h z) • Y z ∈ slopes univ F z) :
    ∀ v, B v = dualRadius d (h x) • A v +
      (dualRadius d (h x) / ((d:ℝ)*h x) * ⟪Y x,v⟫) • Y x := by
  have hY := slope_selection_derivative ha (Y := Y) (Eventually.of_forall hs)
  have hF := slope_selection_derivative hb (Y := fun z => dualRadius d (h z) • Y z) ht
  have he := gradient_eq_slope isOpen_univ (mem_univ _) hd (hs x)
  have hH := hd.hasGradientAt
  rw [he] at hH
  have hu := ((dualRadius_deriv d hh).comp_hasFDerivAt x hH.hasFDerivAt).smul hY
  have hB := hF.unique hu
  intro v
  rw [hB]
  simp [ContinuousLinearMap.smulRight_apply,smul_eq_mul]

end P21481
