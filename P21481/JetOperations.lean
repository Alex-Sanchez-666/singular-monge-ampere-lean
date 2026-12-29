import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import P21481.LineJet
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}

theorem affine_jet (h : LineJet W f p q) (A B : ℝ) :
    LineJet W (fun w => A+B*f w) (fun w v => B*p w v) (fun w v => B*q w v) := by
  intro x v t ht
  obtain ⟨h1,h2⟩ := h x v t ht
  exact ⟨(h1.const_mul B).const_add A,h2.const_mul B⟩

theorem square_jet (h : LineJet W f p q) :
    LineJet W (fun w => (f w)^2) (fun w v => 2*f w*p w v)
      (fun w v => 2*((p w v)^2+f w*q w v)) := by
  intro x v t ht
  obtain ⟨h1,h2⟩ := h x v t ht
  constructor
  · simp only [sq]
    convert! h1.mul h1 using 1
    ring
  · convert! (h1.const_mul 2).mul h2 using 1
    ring

theorem add_jet {g : E → ℝ} {r s : E → E → ℝ}
    (h : LineJet W f p q) (hg : LineJet W g r s) :
    LineJet W (fun w => f w + g w) (fun w v => p w v+r w v)
      (fun w v => q w v+s w v) := by
  intro x v t ht
  obtain ⟨h1,h2⟩ := h x v t ht
  obtain ⟨h3,h4⟩ := hg x v t ht
  exact ⟨h1.add h3,h2.add h4⟩
end P21481
