import P21481.PowerFactor
import P21481.PowerSquareSum
import P21481.AngularSmooth
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff
variable {k : V → ℝ} {τ M : ℝ}

noncomputable def gradientSquare (g : V → ℝ) (w : V) : ℝ := ‖gradient g w‖^2

theorem coneSize_concave (ha : 0 < a) (ht : 0 < τ) (ho : IsOpen W)
    (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hp : ∀ w ∈ W, 0 ≤ k w)
    (hb : let R := gradientSquare (angularIntegral a k)
          ∀ w ∈ W, ∀ v, SquareEstimates ((↑(a+1:ℕ):ℝ)⁻¹) M
            (k w) (lineFirst k w v) (lineSecond k w v)
            (R w) (lineFirst R w v) (lineSecond R w v))
    (ht' : τ ≤ 1) (hs : 20*τ*M ≤ 1) :
    ConcaveOn ℝ W (inverseRoot (a+1) (angularSize a (coneFactor a τ k) (coneFactorD a τ k))) := by
  let R := gradientSquare (angularIntegral a k)
  have hg : ContDiffOn ℝ ∞ (gradient (angularIntegral a k)) W :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp (angularIntegral_smooth a ho hc h0 hk)).2
  have hR : ContDiffOn ℝ ∞ R W := (contDiff_norm_sq ℝ).comp_contDiffOn hg
  have h := square_sum_concave (γ:=(↑(a+1:ℕ):ℝ)⁻¹) (a:=(a:ℝ)) (by positivity)
    (inv_le_one_of_one_le₀ (by simp)) (by exact_mod_cast ha) hc (smooth_line_jet ho hk)
    (smooth_line_jet ho hR) hp (fun _ _ => sq_nonneg _) hb ht ht' hs
  apply h.congr
  intro w hw
  rw [inverseRoot,angularSize,coneFactor_euler ha τ hw ho hc h0 hk,coneFactorD,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
  unfold R gradientSquare
  rw [show ∀ x : ℝ, (1/2)*(-x) = -(x/2) by intro x; ring]
end P21481
