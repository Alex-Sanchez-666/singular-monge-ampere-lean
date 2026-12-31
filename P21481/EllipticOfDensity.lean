import P21481.LocalHessianNonneg
import P21481.C2HessianForm
import P21481.HessianAbsDetOfDensity
import P21481.SpectralBounds
import P21481.SpectralFormLower
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem elliptic_of_density (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} {V f : E → ℝ} (ho : IsOpen D) (hc : ConvexOn ℝ D V)
    (hd : ∀ z ∈ D, ContDiffAt ℝ 2 V z)
    (hm : ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D V A) =
      ∫⁻ z in A, ENNReal.ofReal (f z) ∂μ)
    {x : E} (hx : x ∈ D) (hf : ContinuousAt f x)
    {a B : ℝ} (ha : 0 < a) (hp : a ≤ f x) (hb : 0 < B) (hu : ‖fderiv ℝ (gradient V) x‖ ≤ B) :
    let H := fderiv ℝ (gradient V) x
    H.det = f x ∧ H.toLinearMap.IsSymmetric ∧ ∀ w,
      a / B^(Module.finrank ℝ E - 1) * ‖w‖^2 ≤ ⟪H w,w⟫ ∧ ⟪H w,w⟫ ≤ B*‖w‖^2 := by
  intro H
  have hs := (c2_hessian_form (hd x hx)).1
  obtain ⟨he,hn⟩ := spectral_bounds hs (local_hessian_nonneg ho hc hd hx) hu
  have hpos : 0 ≤ H.det := (Finset.prod_nonneg (fun i _ => (hn i).1)).trans_eq he.symm
  have hdet := hessian_abs_det_of_density μ ho hc hd hm hx hf (ha.trans_le hp)
  rw [abs_of_nonneg hpos] at hdet
  have hl := factor_lower_bound hb hn (hp.trans_eq (hdet.symm.trans he))
  refine ⟨hdet,hs,fun w => ⟨spectral_form_lower hs hl w,?_⟩⟩
  refine (real_inner_le_norm _ _).trans ?_
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((H.le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) (norm_nonneg _)

end P21481
