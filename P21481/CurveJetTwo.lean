import P21481.CurveJetOps
import P21481.C2HessianForm
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem curve_line_jet_two {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x) (v : E) :
    CurveJet (fun t : ℝ => f (x+t • v)) (fun t : ℝ => fderiv ℝ f (x+t • v) v)
      (lineSecond f x v) := by
  have hv (t : ℝ) : HasDerivAt (fun s : ℝ => x+s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have ht : Tendsto (fun s : ℝ => x+s • v) (𝓝 0) (𝓝 x) := by
    simpa using (hv 0).continuousAt.tendsto
  constructor
  · filter_upwards [ht.eventually (h.eventually (by simp))] with t hh
    exact (hh.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hv t)
  have hd := ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hh := (hd.comp_hasDerivAt_of_eq 0 (hv 0) (by simp)).clm_apply (hasDerivAt_const 0 v)
  simpa [Function.comp_def,lineSecond] using hh

omit [FiniteDimensional ℝ E] in
theorem curve_jet_two_comp {y p : ℝ → E} {q : E} (h : CurveJet y p q) {Z : E → ℝ}
    (hz : ContDiffAt ℝ 2 Z (y 0)) :
    CurveJet (fun t => Z (y t)) (fun t => fderiv ℝ Z (y t) (p t))
      (lineSecond Z (y 0) (p 0) + lineFirst Z (y 0) q) := by
  have ht := h.1.self_of_nhds
  constructor
  · filter_upwards [h.1,ht.continuousAt.eventually (hz.eventually (by simp))] with t hy hd
    exact (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hy
  have hd := ((hz.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  exact (hd.comp_hasDerivAt 0 ht).clm_apply h.2

end P21481
