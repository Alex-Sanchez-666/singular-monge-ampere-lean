import P21481.EdgeJet
import Mathlib.Tactic.Ring
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


theorem product_jet {g : E → ℝ} {r s : E → E → ℝ}
    (h : LineJet W f p q) (hg : LineJet W g r s) :
    LineJet W (fun w => f w*g w) (fun w v => p w v*g w+f w*r w v)
      (fun w v => q w v*g w+2*p w v*r w v+f w*s w v) := by
  intro x v t ht
  obtain ⟨h1,h2⟩ := h x v t ht
  obtain ⟨h3,h4⟩ := hg x v t ht
  refine ⟨h1.mul h3,?_⟩
  convert! (h2.mul h3).add (h1.mul h4) using 1
  ring
end P21481
