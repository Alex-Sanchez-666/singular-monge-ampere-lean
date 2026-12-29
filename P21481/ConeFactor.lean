import P21481.WeightedSmooth
import P21481.AngularGradient
import P21481.AngularEuler
import Mathlib.Analysis.Calculus.Gradient.Basic
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff

noncomputable def coneFactor (a : ℕ) (τ : ℝ) (k : V → ℝ) (w : V) : ℝ :=
  1 + τ * angularIntegral a k w

noncomputable def coneFactorD (a : ℕ) (τ : ℝ) (k : V → ℝ) (w : V) : V :=
  τ • gradient (angularIntegral a k) w

variable {k : V → ℝ} {w : V}

theorem coneFactor_deriv (a : ℕ) (τ : ℝ) (hw : w ∈ W)
    (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W) :
    HasFDerivAt (coneFactor a τ k) (innerSL ℝ (coneFactorD a τ k w)) w := by
  have h := ((angularIntegral_smooth a ho hc h0 hk).differentiableOn
    (by simp)).hasGradientAt (ho.mem_nhds hw)
  apply ((h.hasFDerivAt.const_mul τ).const_add 1).congr_fderiv
  ext1 z
  simp [coneFactorD]

theorem coneFactor_euler (ha : 0 < a) (τ : ℝ) (hw : w ∈ W)
    (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W) :
    angularEuler a (coneFactor a τ k) (coneFactorD a τ k) w = (a:ℝ)+τ*k w := by
  have h := ((angularIntegral_smooth a ho hc h0 hk).differentiableOn
    (by simp)).hasGradientAt (ho.mem_nhds hw)
  have hi := angularIntegral_euler ha ho hc h0 hk.continuousOn hw
    (p:=gradient (angularIntegral a k) w) h.hasFDerivAt
  rw [angularEuler,coneFactor,coneFactorD,real_inner_smul_left,← hi]
  ring
end P21481
