import P21481.GraphCurvature
import P21481.EdgeProduct
import P21481.EdgeGraph
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


theorem edge_expansion_power {δ : E → ℝ} {A : E × ℝ → ℝ} {a β c ε M : ℝ}
    (ho : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hp : ∀ w ∈ W, 0 < f w)
    (hd : LineJet W δ p q) (hc : 0 < c)
    (hδ : ∀ w ∈ W, 0 < δ w) (hq : ∀ w ∈ W, ∀ v, c*‖v‖^2 ≤ -q w v)
    (hg : 0 < γ) (hb : 0 ≤ β) (hb' : β ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hM : 0 < M)
    (hsmall : ∀ w ∈ W, δ w ≤ c*ε^2 ∧ δ w^β ≤ ε)
    (hA : ∀ w ∈ W, ContDiffAt ℝ ∞ A (w,δ w^β))
    (hB : ∀ w ∈ W, let x := (w,δ w^β)
      0 ≤ A x ∧ 4*M*ε ≤ A x*a*(1-a) ∧ ‖fderiv ℝ A x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ A) x‖ ≤ M)
    (hx : ∀ w ∈ W, f w^(-γ) = δ w^a*A (w,δ w^β)) :
    ∀ w ∈ W, ∀ v, (1+γ)*(lineFirst f w v)^2 ≤ f w*lineSecond f w v := by
  intro w hw v
  have hj := product_jet (power_jet hd hδ a) (graph_jet (power_jet hd hδ β) hA)
  have h := (jet_unique ho (power_jet (smooth_line_jet ho hf) hp (-γ)) hj
    (fun z hz => hx z hz) hw v).2
  apply power_curvature_converse hg (hp w hw)
  rw [h]
  obtain ⟨h1,h2,h3,h4⟩ := hB w hw
  exact graph_curvature (p:=p w v) v (hδ w hw) hc (hq w hw v) hb hb' ha ha' he he'
    (hsmall w hw).1 (hsmall w hw).2 hM h1 h2 _ _ h3 h4
end P21481
