import P21481.ScalarBrascampLieb
import P21481.CompactWeightSquare
import P21481.DropHessianTerm
import P21481.CoordinateEnergy
import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem scalar_coordinate_bound (h : ScalarBrascampLieb μ) {U V : E → ℝ} {Z : E → E}
    (hu : ConvexOn ℝ univ U) (hv : ConvexOn ℝ univ V)
    (su : ContDiff ℝ 2 U) (sv : ContDiff ℝ (⊤ : ENat) V)
    {K L P : NNReal} (lu : LipschitzWith K U) (lv : LipschitzWith L V) (lz : LipschitzWith P Z)
    {δ : ℝ} (hd : 0 < δ) (e : E) :
    ∃ c : ℝ, (∫⁻ x, ENNReal.ofReal (compactWeight U V δ x) *
      ENNReal.ofReal ((⟪e,Z x⟫ - c)^2) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (compactWeight U V δ x) *
        ENNReal.ofReal ⟪LinearMap.adjoint (fderiv ℝ Z x).toLinearMap e,
          shiftedInverse (fderiv ℝ (gradient V) x).toLinearMap δ
            (LinearMap.adjoint (fderiv ℝ Z x).toLinearMap e)⟫ ∂μ := by
  let F := fullPotential U V δ
  let g := fun x => ⟪e,Z x⟫
  have hg : LipschitzWith (‖innerSL ℝ e‖₊ * P) g := (innerSL ℝ e).lipschitzWith.comp lz
  have sv' : ContDiff ℝ 2 V := sv.of_le (by simp)
  have hp := full_hessian_positive hu hv su sv' hd
  choose T ht using (fun x => positive_form_inverse (fderiv ℝ (gradient F) x).toLinearMap (hp x))
  have hf : ContDiff ℝ 2 F := (su.add sv').add (contDiff_const.smul (contDiff_norm_sq ℝ))
  have hw : (fun x => Real.exp (-F x)) = compactWeight U V δ :=
    funext (fullPotential_weight U V δ)
  have hi : Integrable (fun x => Real.exp (-F x)) μ :=
    hw.symm ▸ compactWeight_integrable μ lu lv hd
  have hi' : Integrable (fun x => Real.exp (-F x) * g x ^ 2) μ := by
    simp only [F,fullPotential_weight]
    exact compactWeight_square μ lu lv hg hd
  obtain ⟨c,hc⟩ := h F g T hf hp ht hi ⟨_,hg⟩ hi'
  simp only [F,fullPotential_weight] at hc
  refine ⟨c,hc.trans (lintegral_mono_ae ?_)⟩
  filter_upwards [lz.ae_differentiableAt (μ := μ)] with x hx
  simp only [g,coordinate_gradient e hx]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (drop_hessian_term hu hv su sv hd x (T x) (ht x) _)) bot_le

end P21481
