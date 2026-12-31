import P21481.WeightedVarianceOfScalar
import P21481.MeanMinimizesLoss
import P21481.DensitySupport
import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Lemma bl in variance.tex. L is the inverse of the Alexandrov Hessian
almost everywhere on the open convex domain. The energy integral can be infinite. -/
theorem nonsmooth_brascamp_lieb (bl : ScalarBrascampLieb μ)
    {D : Set E} {w : E → ℝ≥0∞} {V : E → ℝ} {Z : E → E}
    (ho : IsOpen D) (hv : ConvexOn ℝ D V) (hw : Measurable w)
    (hz : ∀ x ∉ D, w x = 0) (hpos : ∀ x ∈ D, 0 < w x ∧ w x ≠ ∞)
    (hl : ConcaveOn ℝ D (fun x => Real.log (w x).toReal))
    (hb : ∃ R : ℝ, ∀ x ∈ D, ‖Z x‖ ≤ R) (ht : LocallyLipschitzOn D Z)
    (L : E → E →ₗ[ℝ] E)
    (he : ∀ᵐ x ∂μ.restrict D, ∃ C : E →L[ℝ] E,
      SecondExpansion V x (gradient V x) C ∧ (∀ v ≠ 0, 0 < ⟪C v,v⟫) ∧
      ∀ v, L x (C v) = v)
    (hm : (∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂μ.withDensity w) ≠ ∞)
    (π : Measure E) [IsProbabilityMeasure π] (c : ℝ≥0∞)
    (hπ : π = c • (μ.withDensity w).withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) :
    (∫⁻ x, ENNReal.ofReal (‖Z x - ∫ y, Z y ∂π‖^2) ∂π) ≤
      ∫⁻ x, ENNReal.ofReal (LinearMap.trace ℝ E ((fderiv ℝ Z x).toLinearMap.comp
        ((L x).comp (LinearMap.adjoint (fderiv ℝ Z x).toLinearMap)))) ∂π := by
  let ν := μ.withDensity w
  let ρ := fun x => ENNReal.ofReal (Real.exp (-V x))
  let G := fun x => ENNReal.ofReal (LinearMap.trace ℝ E ((fderiv ℝ Z x).toLinearMap.comp
    ((L x).comp (LinearMap.adjoint (fderiv ℝ Z x).toLinearMap))))
  have hs : ∀ᵐ x ∂ν, x ∈ D := density_support μ ho.measurableSet hz
  have hsp : ∀ᵐ x ∂π, x ∈ D := hπ.symm ▸ normalized_support hs ρ c
  have hr : AEMeasurable ρ ν :=
    (continuous_on_ae ho hs (Real.continuous_exp.comp_continuousOn
      (hv.continuousOn ho).neg)).ennreal_ofReal
  have hi := lintegral_withDensity_eq_lintegral_mul_non_measurable₀ ν hr
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  have hh := weighted_variance_of_scalar μ bl D w V Z (fun x => ρ x * G x)
    ho hv hw hz hpos hl hm hb ht
  obtain ⟨R,hR⟩ := hb
  refine Exists.elim (hh ?_) ?_
  · have hd : ν ≪ μ.restrict D := by
      have heq : ν.restrict D = ν := Measure.restrict_eq_self_of_ae_mem hs
      rw [← heq]
      exact (withDensity_absolutelyContinuous μ w).restrict D
    filter_upwards [hd.ae_le he] with x hx
    obtain ⟨C,hc,hp,hi'⟩ := hx
    exact ⟨C,L x,hc,hp,hi',le_rfl⟩
  · intro a ha
    have hZ := (continuous_on_ae ho hsp ht.continuousOn).aestronglyMeasurable
    refine (mean_minimizes_loss π hZ (hsp.mono hR) a).trans ?_
    change π = c • ν.withDensity ρ at hπ
    rw [hπ,lintegral_smul_measure,lintegral_smul_measure,hi,hi]
    exact mul_le_mul_of_nonneg_left ha bot_le

end P21481
