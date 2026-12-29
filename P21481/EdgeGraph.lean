import Mathlib.Analysis.Calculus.Deriv.Prod
import P21481.EdgeJet
open Set Metric Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {f : E → ℝ} {p q : E → E → ℝ} {γ : ℝ}


theorem graph_jet {A : E × ℝ → ℝ}
    (hf : LineJet W f p q) (hA : ∀ x ∈ W, ContDiffAt ℝ ∞ A (x,f x)) :
    LineJet W (fun x => A (x,f x))
      (fun x v => fderiv ℝ A (x,f x) (v,p x v))
      (fun x v => fderiv ℝ (fderiv ℝ A) (x,f x) (v,p x v) (v,p x v) +
        fderiv ℝ A (x,f x) (0,q x v)) := by
  intro x v t ht
  obtain ⟨h1,h2⟩ := hf x v t ht
  have hv : HasDerivAt (fun s : ℝ => x+s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hu := hv.prodMk h1
  have ha := ((hA _ ht).differentiableAt (by simp)).hasFDerivAt
  have hb := (((hA _ ht).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨ha.comp_hasDerivAt_of_eq t hu rfl,?_⟩
  exact (hb.comp_hasDerivAt_of_eq t hu rfl).clm_apply ((hasDerivAt_const t v).prodMk h2)
end P21481
