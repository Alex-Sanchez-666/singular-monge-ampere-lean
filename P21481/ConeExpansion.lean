import P21481.ConeGradientCollar
import P21481.EdgeExpansion
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff
variable {k : V → ℝ} {K : Set V} {c β : ℝ}

def amplitudeBounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → ℝ) (x : F) (M : ℝ) : Prop :=
  ‖fderiv ℝ g x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M

theorem cone_powers_of_expansion {A : V × ℝ → ℝ} {ε M : ℝ} {q : V → ℝ} (ha : 0 < a) (ho : IsOpen W)
    (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hp : ∀ w ∈ W, 0 ≤ k w)
    (hβ : 0 ≤ β) (hβ' : β < 1)
    (hq : ∀ z ∈ W, q z < 1)
    (hr : ∀ z ∈ W, ∀ r ∈ Ioo (0:ℝ) 1, q (r • z) = r^2*q z)
    (hedge : ∀ z ∈ W, z ∉ K → k z = (1-q z)^(-β))
    (hK : IsCompact K) (hi : K ⊆ W) (hc' : 0 < c)
    (hb : ∀ w ∈ K, ∀ v, c*‖v‖^2 ≤ lineSecond k w v)
    (hs : ContDiffOn ℝ ∞ q (W \ K))
    (hq2 : ∀ w ∈ W \ K, ∀ v, c*‖v‖^2 ≤ lineSecond q w v)
    (he : 0 < ε) (he' : ε ≤ 1) (hM : 0 < M)
    (hsmall : ∀ w ∈ W \ K, 1-q w ≤ c*ε^2 ∧ (1-q w)^β ≤ ε)
    (hA : ∀ w ∈ W \ K, ContDiffAt ℝ ∞ A (w,(1-q w)^β))
    (hB : ∀ w ∈ W \ K, let x := (w,(1-q w)^β)
      let b := β*(↑(a+1:ℕ):ℝ)⁻¹
      0 ≤ A x ∧ 4*M*ε ≤ A x*b*(1-b) ∧ amplitudeBounds A x M)
    (hx : let R := gradientSquare (angularIntegral a k)
          let γ := (↑(a+1:ℕ):ℝ)⁻¹
          ∀ w ∈ W \ K, 0 < R w ∧ R w^(-(γ/2)) = (1-q w)^(β*γ)*A (w,(1-q w)^β)) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ConcaveOn ℝ W (inverseRoot a (coneFactor a τ k)) ∧
      ConcaveOn ℝ W (inverseRoot (a+1) (angularSize a (coneFactor a τ k) (coneFactorD a τ k))) := by
  apply cone_powers_of_gradient_collar ha ho hc h0 hk hp hβ hβ' hq hr hedge hK hi hc' hb hs
    (fun w hw v => le_trans (by positivity) (hq2 w hw v))
  intro R γ w hw h
  have hg : ContDiffOn ℝ ∞ (gradient (angularIntegral a k)) W :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp (angularIntegral_smooth a ho hc h0 hk)).2
  have hR : ContDiffOn ℝ ∞ R W := (contDiff_norm_sq ℝ).comp_contDiffOn hg
  have hγ : γ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hγ' : 0 < γ := by unfold γ; positivity
  have hmul : β*γ ≤ 1 := (mul_le_of_le_one_right hβ hγ).trans hβ'.le
  have hu := ho.sdiff hK.isClosed
  have hd : LineJet (W \ K) (fun z => 1-q z) (fun z v => -lineFirst q z v)
      (fun z v => -lineSecond q z v) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using affine_jet (smooth_line_jet hu hs) 1 (-1)
  refine ⟨(hx w ⟨hw,h⟩).1,?_⟩
  exact edge_expansion_power (γ:=γ/2) hu (hR.mono sdiff_subset) (fun z hz => (hx z hz).1)
    hd hc' (fun z hz => sub_pos.mpr (hq z hz.1))
    (fun z hz v => by simpa only [neg_neg] using hq2 z hz v) (by positivity)
    hβ hβ'.le (by positivity) hmul he he' hM hsmall hA hB (fun z hz => (hx z hz).2) w ⟨hw,h⟩
end P21481
