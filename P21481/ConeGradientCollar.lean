import P21481.ConeCollar
import P21481.KernelCollar
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff
variable {k : V → ℝ} {K : Set V} {c β : ℝ}

theorem cone_powers_of_gradient_collar {q : V → ℝ} (ha : 0 < a) (ho : IsOpen W)
    (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hp : ∀ w ∈ W, 0 ≤ k w)
    (hβ : 0 ≤ β) (hβ' : β < 1)
    (hq : ∀ z ∈ W, q z < 1)
    (hr : ∀ z ∈ W, ∀ r ∈ Ioo (0:ℝ) 1, q (r • z) = r^2*q z)
    (hedge : ∀ z ∈ W, z ∉ K → k z = (1-q z)^(-β))
    (hK : IsCompact K) (hi : K ⊆ W) (hc' : 0 < c)
    (hb : ∀ w ∈ K, ∀ v, c*‖v‖^2 ≤ lineSecond k w v)
    (hs : ContDiffOn ℝ ∞ q (W \ K))
    (hq2 : ∀ w ∈ W \ K, ∀ v, 0 ≤ lineSecond q w v)
    (he : let R := gradientSquare (angularIntegral a k)
          let γ := (↑(a+1:ℕ):ℝ)⁻¹
          ∀ w ∈ W, w ∉ K → 0 < R w ∧ ∀ v,
            (1+γ/2)*(lineFirst R w v)^2 ≤ R w*lineSecond R w v) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ConcaveOn ℝ W (inverseRoot a (coneFactor a τ k)) ∧
      ConcaveOn ℝ W (inverseRoot (a+1) (angularSize a (coneFactor a τ k) (coneFactorD a τ k))) := by
  apply cone_powers_of_collar ha ho hc h0 hk hp hβ hβ' hq hr hedge hK hi hc' hb
  intro R γ w hw h
  have hγ : γ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hmul : β*γ ≤ 1 := (mul_le_of_le_one_right hβ hγ).trans hβ'.le
  obtain ⟨h1,h2⟩ := kernel_collar_power (ho.sdiff hK.isClosed) (hk.mono sdiff_subset) hs
    (fun z hz => hq z hz.1) hq2 (fun z hz => hedge z hz.1 hz.2) hβ hmul (w:=w) ⟨hw,h⟩
  exact ⟨h1,(he w hw h).1,fun v => ⟨h2 v,(he w hw h).2 v⟩⟩
end P21481
