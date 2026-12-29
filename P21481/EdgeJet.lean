import P21481.LineJet
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


theorem power_jet (h : LineJet W f p q) (hp : ∀ z ∈ W, 0 < f z) (b : ℝ) :
    LineJet W (fun z => f z ^ b) (fun z v => p z v*b*f z^(b-1))
      (fun z v => q z v*b*f z^(b-1) + p z v*b*(p z v*(b-1)*f z^(b-1-1))) := by
  intro x v t ht
  obtain ⟨h1,h2⟩ := h x v t ht
  exact ⟨h1.rpow_const (.inl (hp _ ht).ne'), ((h2.mul_const b).mul
    (h1.rpow_const (p:=b-1) (.inl (hp _ ht).ne')))⟩

theorem jet_unique {g : E → ℝ} {r s : E → E → ℝ}
    (ho : IsOpen W) (h : LineJet W f p q) (hg : LineJet W g r s) (he : EqOn f g W)
    {w : E} (hw : w ∈ W) (v : E) : p w v = r w v ∧ q w v = s w v := by
  have aux (x : E) (hx : x ∈ W) :
      ∀ᶠ t : ℝ in 𝓝 0, x+t • v ∈ W := by
    have hc : Continuous (fun t : ℝ => x+t • v) := by fun_prop
    exact hc.continuousAt.eventually (ho.eventually_mem (by simpa using hx))
  have h1 (x : E) (hx : x ∈ W) : p x v = r x v := by
    have hm : x+(0:ℝ) • v ∈ W := by simpa using hx
    have heq : (fun t : ℝ => f (x+t • v)) =ᶠ[𝓝 0] (fun t => g (x+t • v)) :=
      (aux x hx).mono fun _ ht => he ht
    simpa using (h x v 0 hm).1.unique ((hg x v 0 hm).1.congr_of_eventuallyEq heq)
  refine ⟨h1 w hw,?_⟩
  have hm : w+(0:ℝ) • v ∈ W := by simpa using hw
  have heq : (fun t : ℝ => p (w+t • v) v) =ᶠ[𝓝 0] (fun t => r (w+t • v) v) :=
    (aux w hw).mono fun _ ht => h1 _ ht
  simpa using (h w v 0 hm).2.unique ((hg w v 0 hm).2.congr_of_eventuallyEq heq)
end P21481
