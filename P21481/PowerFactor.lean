import P21481.ConePositive
import P21481.AngularPower
import P21481.PowerLines
import P21481.JetOperations
import P21481.PowerSum
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff
variable {k : V → ℝ} {τ M : ℝ}

theorem coneFactor_concave (a : ℕ) (ht : 0 < τ) (ho : IsOpen W)
    (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hp : ∀ w ∈ W, 0 ≤ k w)
    (hb : ∀ w ∈ W, ∀ v, 0 ≤ lineSecond (angularIntegral a k) w v ∧
      (lineFirst (angularIntegral a k) w v)^2 ≤ M*lineSecond (angularIntegral a k) w v)
    (hs : (1+(a:ℝ)⁻¹)*τ*M ≤ 1) :
    ConcaveOn ℝ W (inverseRoot a (coneFactor a τ k)) := by
  refine concave_power_of_lines (γ:=(a:ℝ)⁻¹) (by positivity) hc
    (fun _ hw => coneFactor_positive a ht hc h0 hp hw)
    (affine_jet (smooth_line_jet ho (angularIntegral_smooth a ho hc h0 hk)) 1 τ) ?_
  intro w hw v
  have hi : 0 ≤ angularIntegral a k w := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro r hr
    have hh := segment_mem_domain hc h0 hw (show r ∈ uIcc (0:ℝ) 1 by
      rwa [uIcc_of_le zero_le_one])
    exact mul_nonneg (pow_nonneg hr.1 _) (hp _ hh)
  exact perturb_power_bound (by positivity) hi (hb w hw v).1 (hb w hw v).2 ht.le hs
end P21481
