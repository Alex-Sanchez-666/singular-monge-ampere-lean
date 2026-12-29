import Mathlib.Analysis.Calculus.ContDiff.Comp
import P21481.LineJet
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}

def CurveJet (f p : ℝ → E) (q : E) : Prop :=
  (∀ᶠ t : ℝ in 𝓝 0, HasDerivAt f (p t) t) ∧ HasDerivAt p q 0

theorem curve_line_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (h : ContDiffAt ℝ ∞ f x) (v : E) :
    CurveJet (fun t : ℝ => f (x+t • v)) (fun t : ℝ => fderiv ℝ f (x+t • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v) := by
  have hv (t : ℝ) : HasDerivAt (fun s : ℝ => x+s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have ht : Tendsto (fun s : ℝ => x+s • v) (𝓝 0) (𝓝 x) := by
    simpa using (hv 0).continuousAt.tendsto
  constructor
  · filter_upwards [ht.eventually ((h.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually
      (by simp))] with t hh
    exact (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hv t)
  have hd := ((h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hh := (hd.comp_hasDerivAt_of_eq 0 (hv 0) (by simp)).clm_apply (hasDerivAt_const 0 v)
  simpa [Function.comp_def] using hh

theorem curveJet_unique {f p g r : ℝ → E} {q s : E}
    (hf : CurveJet f p q) (hg : CurveJet g r s) (he : f =ᶠ[𝓝 0] g) :
    p 0 = r 0 ∧ q = s := by
  have h : p =ᶠ[𝓝 0] r := by
    filter_upwards [hf.1,hg.1,he.eventuallyEq_nhds] with t ht hu hv
    exact ht.unique (hu.congr_of_eventuallyEq hv)
  exact ⟨h.eq_of_nhds,hf.2.unique (hg.2.congr_of_eventuallyEq h)⟩
end P21481
