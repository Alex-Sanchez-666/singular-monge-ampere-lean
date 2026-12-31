import P21481.CurveJetTwo
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem undo_dilation_second {F Z : E → ℝ} {x : E} {s K : ℝ}
    (hs : 0 < s) (hk : 0 < K) (hf : ContDiffAt ℝ 2 F x)
    (he : ∀ y, F y = Z (s • y) / K) :
    ContDiffAt ℝ 2 Z (s • x) ∧
      ∀ v : E, lineSecond Z (s • x) v = K * (s⁻¹)^2 * lineSecond F x v := by
  have hZ : Z = fun z => K * F (s⁻¹ • z) := by
    funext z
    rw [he,smul_inv_smul₀ hs.ne',mul_div_cancel₀ _ hk.ne']
  have hc : ContDiffAt ℝ 2 Z (s • x) := by
    rw [hZ]
    have ha : ContDiffAt ℝ 2 F (s⁻¹ • s • x) := by rwa [inv_smul_smul₀ hs.ne']
    exact contDiffAt_const.mul (ha.comp _ (contDiffAt_const.smul contDiffAt_id))
  refine ⟨hc,?_⟩
  intro v
  have h1 := curve_line_jet_two hc v
  have h2 := curve_line_jet_two hf (s⁻¹ • v)
  have h3 : CurveJet (fun _ => K) (fun _ => (0:ℝ)) 0 :=
    ⟨Eventually.of_forall fun t => hasDerivAt_const t _,hasDerivAt_const 0 _⟩
  have h := (curveJet_unique h1 (curveJet_smul h3 h2) (by
    apply Eventually.of_forall
    intro t
    rw [hZ]
    dsimp only
    rw [smul_add,inv_smul_smul₀ hs.ne',smul_comm s⁻¹ t,smul_eq_mul])).2
  simpa only [lineSecond,map_smul,smul_apply,smul_eq_mul,zero_mul,add_zero,
    sq,mul_assoc] using h

end P21481
