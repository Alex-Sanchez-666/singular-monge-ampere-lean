import P21481.NormLineJet
import P21481.CurveJetTwo
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped ContDiff

omit [FiniteDimensional ℝ E] in
theorem direction_acceleration {θ : E} (hθ : ‖θ‖ = 1) (v : E) (r : ℝ) :
    let y := fun z : E => r • (‖z‖⁻¹ • z)
    let a := ⟪v,θ⟫
    let w := r • (v - a • θ)
    fderiv ℝ y θ v = w ∧ fderiv ℝ (fderiv ℝ y) θ v v =
      -((2*a) • w + (‖v‖^2-a^2) • (r • θ)) := by
  intro y a w
  let p := fun t : ℝ => θ+t • v
  have ht : θ ≠ 0 := norm_pos_iff.mp (by rw [hθ]; norm_num)
  have hy : ContDiffAt ℝ ∞ y θ :=
    contDiffAt_const.smul (((contDiffAt_norm ℝ ht).inv (norm_ne_zero_iff.mpr ht)).smul contDiffAt_id)
  have hj := curveJet_smul (norm_line_jet hθ v) (curve_line_jet hy v)
  have hp (t : ℝ) : HasDerivAt p v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add θ
  have hk : CurveJet (fun t => r • p t) (fun _ => r • v) 0 :=
    ⟨Eventually.of_forall fun t => (hp t).const_smul r,hasDerivAt_const 0 _⟩
  have he : (fun t => ‖p t‖ • y (p t)) =ᶠ[𝓝 (0:ℝ)] fun t => r • p t := by
    filter_upwards [(hp 0).continuousAt.eventually_ne (by simpa [p] using ht)] with t h
    unfold y
    rw [smul_comm ‖p t‖ r,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
  obtain ⟨h1,h2⟩ := curveJet_unique hj hk he
  have hy' : y θ = r • θ := by simp [y,hθ]
  simp only [zero_smul,add_zero,hθ,hy',one_smul,div_one] at h1 h2
  have hw : fderiv ℝ y θ v = w := by
    rw [eq_sub_iff_add_eq.mpr h1]
    unfold w a
    rw [smul_sub,smul_comm r ⟪v,θ⟫]
  refine ⟨hw,?_⟩
  rw [hw] at h2
  apply eq_neg_of_add_eq_zero_left
  unfold a
  rw [two_mul,add_smul]
  simpa only [add_assoc] using h2

end P21481
