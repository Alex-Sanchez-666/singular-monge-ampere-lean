import P21481.AngularMajorant
import P21481.AngularGradientBound
import P21481.ConePowers
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff
variable {k : V → ℝ} {K : Set V} {c β : ℝ}

theorem cone_powers_of_collar {q : V → ℝ} (ha : 0 < a) (ho : IsOpen W)
    (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hp : ∀ w ∈ W, 0 ≤ k w)
    (hβ : 0 ≤ β) (hβ' : β < 1)
    (hq : ∀ z ∈ W, q z < 1)
    (hr : ∀ z ∈ W, ∀ r ∈ Ioo (0:ℝ) 1, q (r • z) = r^2*q z)
    (hedge : ∀ z ∈ W, z ∉ K → k z = (1-q z)^(-β))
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
  obtain ⟨L,hL⟩ := angular_uniform_bound a hc h0 hk.continuousOn hp hK hi hβ hβ' hq hr hedge
  have hker : ∀ z ∈ W, z ∉ K → 0 < k z ∧ ∀ v,
      (lineFirst k z v)^2 ≤ k z*lineSecond k z v := by
    intro z hz h
    obtain ⟨h1,_,h2⟩ := he z hz h
    refine ⟨h1,fun v => ?_⟩
    exact le_trans (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity)))
      (h2 v).1
  obtain ⟨N,hN⟩ := angular_gradient_bound a ho hc h0 hk hp hK hi hc' hb hker hL
  exact cone_powers_eventually ha ho hc h0 hk hp hN hK hi hc' hb he
end P21481
