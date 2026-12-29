import P21481.ConeCalculus
import P21481.AngularTwoTerms
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff
variable {k : V → ℝ} {τ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem coneFactor_positive (a : ℕ) (ht : 0 < τ) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hp : ∀ w ∈ W, 0 ≤ k w) {w : V} (hw : w ∈ W) : 0 < coneFactor a τ k w := by
  have hi : 0 ≤ angularIntegral a k w := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro r hr
    have hh := segment_mem_domain hc h0 hw (show r ∈ uIcc (0:ℝ) 1 by
      rwa [uIcc_of_le zero_le_one])
    exact mul_nonneg (pow_nonneg hr.1 _) (hp _ hh)
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht.le hi)

theorem coneSize_positive (ha : 0 < a) (ht : 0 < τ) (hw : IsOpen W)
    (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hp : ∀ w ∈ W, 0 ≤ k w) {w : V} (h : w ∈ W) :
    0 < angularSize a (coneFactor a τ k) (coneFactorD a τ k) w := by
  rw [angularSize,coneFactor_euler ha τ h hw hc h0 hk]
  have := hp w h
  positivity
end P21481
