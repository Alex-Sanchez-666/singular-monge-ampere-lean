import P21481.ChooseEdgeCollar
import P21481.GradientAmplitude
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff
variable {k : V → ℝ} {U : Set V} {c β : ℝ}

/-- Qualitative smooth extension of the rescaled gradient suffices for both
power concavity assertions. No collar width or derivative bounds are inputs. -/
theorem cone_powers_of_extension {G : V × ℝ → V} {q : V → ℝ}
    (ha : 0 < a) (ho : IsOpen W) (hw : IsCompact (closure W))
    (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hp : ∀ w ∈ W, 0 ≤ k w)
    (hβ : 0 < β) (hβ' : β < 1)
    (hq : ∀ z ∈ W, q z < 1) (hcont : Continuous q)
    (hz : ∀ w ∈ frontier W, q w = 1)
    (hr : ∀ z ∈ W, ∀ r ∈ Ioo (0:ℝ) 1, q (r • z) = r^2*q z)
    (hu : IsOpen U) (hf : frontier W ⊆ U)
    (hedge : ∀ z ∈ W ∩ U, k z = (1-q z)^(-β))
    (hc' : 0 < c) (hb : ∀ w ∈ W, ∀ v, c*‖v‖^2 ≤ lineSecond k w v)
    (hs : ContDiffOn ℝ ∞ q (W ∩ U))
    (hq2 : ∀ w ∈ W ∩ U, ∀ v, c*‖v‖^2 ≤ lineSecond q w v)
    (hG : ∀ w ∈ closure W ∩ U, let x := (w,(1-q w)^β)
       ContDiffAt ℝ ∞ G x ∧ G x ≠ 0)
    (hx : ∀ w ∈ W ∩ U, G (w,(1-q w)^β) = (1-q w)^β • gradient (angularIntegral a k) w) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ConcaveOn ℝ W (inverseRoot a (coneFactor a τ k)) ∧
      ConcaveOn ℝ W (inverseRoot (a+1) (angularSize a (coneFactor a τ k) (coneFactorD a τ k))) := by
  let γ := (↑(a+1:ℕ):ℝ)⁻¹
  have hγ : γ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hγ' : 0 < γ := by unfold γ; positivity
  have hmul : β*γ < 1 := (mul_le_of_le_one_right hβ.le hγ).trans_lt hβ'
  obtain ⟨K,M,ε,hK,hi,hsub,hM,he,he',hsmall,hB⟩ :=
    choose_edge_collar (δ:=fun w => 1-q w) (A:=edgeAmplitude G γ) ho hw hu hf
      (continuous_const.sub hcont) (fun w h => sub_eq_zero.mpr (hz w h).symm)
      hβ hc' (mul_pos hβ hγ') hmul
      (fun w h => ⟨edgeAmplitude_smooth (hG w h).1 (hG w h).2 γ,
        edgeAmplitude_positive (hG w h).2 γ⟩)
  have h1 : W \ K ⊆ W ∩ U := fun _ h => ⟨h.1,hsub h⟩
  have h2 : W \ K ⊆ closure W ∩ U := fun _ h => ⟨subset_closure h.1,hsub h⟩
  refine cone_powers_of_expansion (A:=edgeAmplitude G γ) ha ho hc h0 hk hp hβ.le hβ'
    hq hr (fun z h hn => hedge z (h1 ⟨h,hn⟩)) hK hi hc' (fun w h => hb w (hi h))
    (hs.mono h1) (fun w h => hq2 w (h1 h)) he he' hM hsmall
    (fun w h => edgeAmplitude_smooth (hG w (h2 h)).1 (hG w (h2 h)).2 γ) hB ?_
  intro _ _ w h
  exact edgeAmplitude_identity (sub_pos.mpr (hq w h.1)) (hG w (h2 h)).2 (hx w (h1 h)) γ
end P21481
