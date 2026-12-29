import P21481.PowerSize
import P21481.CompactJet
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff
variable {k : V → ℝ} {K : Set V} {c N : ℝ}

theorem cone_powers_eventually (ha : 0 < a) (ho : IsOpen W)
    (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hp : ∀ w ∈ W, 0 ≤ k w)
    (hV : ∀ w ∈ W, ∀ v, 0 ≤ lineSecond (angularIntegral a k) w v ∧
      (lineFirst (angularIntegral a k) w v)^2 ≤ N*lineSecond (angularIntegral a k) w v)
    (hK : IsCompact K) (hi : K ⊆ W) (hc' : 0 < c)
    (hb : ∀ w ∈ K, ∀ v, c*‖v‖^2 ≤ lineSecond k w v)
    (he : let R := gradientSquare (angularIntegral a k)
          let γ := (↑(a+1:ℕ):ℝ)⁻¹
          ∀ w ∈ W, w ∉ K → 0 < k w ∧ 0 < R w ∧ ∀ v,
            (1+γ)*(lineFirst k w v)^2 ≤ k w*lineSecond k w v ∧
            (1+γ/2)*(lineFirst R w v)^2 ≤ R w*lineSecond R w v) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ConcaveOn ℝ W (inverseRoot a (coneFactor a τ k)) ∧
      ConcaveOn ℝ W (inverseRoot (a+1) (angularSize a (coneFactor a τ k) (coneFactorD a τ k))) := by
  let R := gradientSquare (angularIntegral a k)
  have hg : ContDiffOn ℝ ∞ (gradient (angularIntegral a k)) W :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp (angularIntegral_smooth a ho hc h0 hk)).2
  have hR : ContDiffOn ℝ ∞ R W := (contDiff_norm_sq ℝ).comp_contDiffOn hg
  obtain ⟨M,_,hM⟩ := compact_line_estimates (γ:=(↑(a+1:ℕ):ℝ)⁻¹) ho hk hR hK hi hc' hb
  have small (A B : ℝ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, A*τ*B ≤ 1 := by
    have hh : ContinuousWithinAt (fun τ : ℝ => A*τ*B) (Ioi 0) 0 := by fun_prop
    exact hh.eventually (ge_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin, small (1+(a:ℝ)⁻¹) N, small 20 M,
    small 1 1] with τ ht h1 h2 h3
  refine ⟨coneFactor_concave a ht ho hc h0 hk hp hV h1,
    coneSize_concave ha ht ho hc h0 hk hp ?_ (by simpa using h3) h2⟩
  intro _ w hw v
  by_cases h : w ∈ K
  · exact hM w h v
  obtain ⟨h4,h5,h6⟩ := he w hw h
  exact Or.inr ⟨h4,h5,h6 v⟩
end P21481
