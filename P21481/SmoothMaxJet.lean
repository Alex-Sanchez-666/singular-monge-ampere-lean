import P21481.SmoothPlus
import P21481.EdgeJet
import Mathlib.Analysis.Calculus.Deriv.Slope
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}

open Real

noncomputable def smoothMax (f g : E → ℝ) (x : E) := f x + smoothPlus (g x - f x)

noncomputable def joinSecond (u p q r s : ℝ) : ℝ :=
  q + (deriv smoothTransition u*(r-p)*(r-p) + smoothTransition u*(s-q))

theorem smoothMax_jet {g : E → ℝ} {r s : E → E → ℝ}
    (h : LineJet W f p q) (hg : LineJet W g r s) :
    LineJet W (smoothMax f g)
      (fun x v => p x v + smoothTransition (g x-f x)*(r x v-p x v))
      (fun x v => joinSecond (g x-f x) (p x v) (q x v) (r x v) (s x v)) := by
  intro x v t ht
  obtain ⟨h1,h2⟩ := h x v t ht
  obtain ⟨h3,h4⟩ := hg x v t ht
  have hd := h3.sub h1
  have hj := (show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).differentiable (by simp)
  exact ⟨h1.add ((smoothPlus_deriv _).comp t hd),
    h2.add ((((hj _).hasDerivAt).comp t hd).mul (h4.sub h2))⟩

theorem joinSecond_lower {u p q r s L : ℝ} (hq : L ≤ q) (hs : L ≤ s) :
    L ≤ joinSecond u p q r s := by
  have hd : 0 ≤ deriv smoothTransition u := smoothTransition.monotone.deriv_nonneg
  unfold joinSecond
  linarith only [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr (smoothTransition.le_one u)),
    mul_le_mul_of_nonneg_left hs (smoothTransition.nonneg u),mul_nonneg hd (sq_nonneg (r-p))]
end P21481
