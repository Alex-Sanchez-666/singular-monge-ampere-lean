import Mathlib.Analysis.Calculus.ContDiff.Operations
import P21481.CurveJetOps
import Mathlib.Tactic.Ring
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}


theorem curveJet_scalar_comp {y r : ℝ → E} {s : E} (h : CurveJet y r s) {ρ : E → ℝ}
    (hs : ContDiffAt ℝ ∞ ρ (y 0)) :
    CurveJet (fun t => ρ (y t)) (fun t => fderiv ℝ ρ (y t) (r t))
      (lineSecond ρ (y 0) (r 0) + lineFirst ρ (y 0) s) := by
  have ht := h.1.self_of_nhds
  constructor
  · filter_upwards [h.1,ht.continuousAt.eventually
      ((hs.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp))] with t hy hd
    exact (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hy
  have hd := ((hs.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  exact (hd.comp_hasDerivAt 0 ht).clm_apply h.2

theorem weighted_composition_second {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → ℝ} {w : E → F} {f : F → ℝ}
    (hg : ContDiffAt ℝ ∞ g x) (hw : ContDiffAt ℝ ∞ w x) (hf : ContDiffAt ℝ ∞ f (w x))
    (v : E) :
    lineSecond (fun z => g z * f (w z)) x v =
      lineSecond g x v * f (w x) +
      2 * lineFirst g x v * lineFirst f (w x) (fderiv ℝ w x v) +
      g x * (lineSecond f (w x) (fderiv ℝ w x v) +
        lineFirst f (w x) (fderiv ℝ (fderiv ℝ w) x v v)) := by
  have hh := curve_line_jet (hg.mul (hf.comp x hw)) v
  have ht := curveJet_scalar_comp (ρ:=f) (curve_line_jet hw v) (by simpa using hf)
  have hu := (curveJet_unique hh (curveJet_smul (curve_line_jet hg v) ht)
    (EventuallyEq.rfl)).2
  simp only [zero_smul,add_zero,smul_eq_mul] at hu
  simp only [lineFirst,lineSecond,Function.comp_def] at hu ⊢
  rw [hu]
  ring
end P21481
