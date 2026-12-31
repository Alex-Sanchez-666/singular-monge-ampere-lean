import P21481.CurveJetOps
import P21481.ModelGradient
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem norm_line_jet {θ : E} (hθ : ‖θ‖ = 1) (v : E) :
    let p := fun t : ℝ => θ + t • v
    CurveJet (fun t => ‖p t‖) (fun t => ⟪v,p t⟫ / ‖p t‖) (‖v‖^2 - ⟪v,θ⟫^2) := by
  intro p
  have hp (t : ℝ) : HasDerivAt p v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add θ
  have h (t : ℝ) (ht : p t ≠ 0) :
      HasDerivAt (fun s => ‖p s‖) (⟪v,p t⟫ / ‖p t‖) t := by
    have hh := (hp t).norm_sq.sqrt (by positivity : ‖p t‖^2 ≠ 0)
    simp only [Real.sqrt_sq (norm_nonneg _)] at hh
    rw [real_inner_comm]
    simpa only [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] using hh
  have hn : p 0 ≠ 0 := norm_pos_iff.mp (by simp [p,hθ])
  refine ⟨((hp 0).continuousAt.eventually_ne hn).mono h,?_⟩
  have hd := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 (hp 0)
  have he := hd.div (h 0 hn) (norm_ne_zero_iff.mpr hn)
  simpa [Function.comp_def,p,hθ,real_inner_self_eq_norm_sq,pow_two] using! he

end P21481
