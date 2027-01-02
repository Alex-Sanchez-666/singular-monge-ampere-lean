import P21481.PolarLaplacian
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem local_scaled_jet {f g : E → ℝ} {x y v w : E} {a : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g y)
    (he : ∀ᶠ t : ℝ in 𝓝 0, f (x+t • v) = a * g (y+t • w)) :
    lineFirst f x v = a * lineFirst g y w ∧ lineSecond f x v = a * lineSecond g y w := by
  have hc : CurveJet (fun _ => a) (fun _ => 0) 0 :=
    ⟨Eventually.of_forall fun t => hasDerivAt_const t _,hasDerivAt_const 0 _⟩
  have h := curveJet_unique (curve_line_jet_two hf v)
    (curveJet_smul hc (curve_line_jet_two hg w)) he
  simpa only [zero_smul,zero_mul,add_zero,smul_eq_mul,lineFirst] using h

theorem radial_jet_cancel {f g : E → ℝ} {θ : E} {r a : ℝ}
    (hr : 0 < r) (hf : ContDiffAt ℝ 2 f (r • θ)) (hg : ContDiffAt ℝ 2 g (r • θ))
    (he : ∀ s : ℝ, 0 < s → f (s • θ) = a * g (s • θ)) :
    lineFirst f (r • θ) θ = a * lineFirst g (r • θ) θ ∧
    lineSecond f (r • θ) θ = a * lineSecond g (r • θ) θ := by
  apply local_scaled_jet hf hg
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hr)] with t ht
  rw [← add_smul]
  exact he _ (by linarith)
end P21481
