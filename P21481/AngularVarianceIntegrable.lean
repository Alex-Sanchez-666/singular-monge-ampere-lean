import P21481.ReciprocalSupportFinite
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem angular_variance_integrable (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E) (m : E)
    (hp : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, 0 < bodyGain K θ 0)
    (hf : (∫⁻ θ, ENNReal.ofReal ((bodyGain K (θ:E) 0)⁻¹) ∂μ.toSphere) ≠ ∞) :
    let h := fun x => bodyGain K x 0
    Integrable (fun θ : sphere (0:E) 1 => ‖gradient h θ - m‖^2 / h θ) μ.toSphere := by
  intro h
  have hm : Measurable (fun θ : sphere (0:E) 1 => h θ) :=
    (bodyGain_rank_continuous K 0).measurable.comp measurable_subtype_coe
  have hi := integrable_toReal_of_lintegral_ne_top
    hm.inv.ennreal_ofReal.aemeasurable hf
  obtain ⟨M,hM⟩ := K.isCompact.exists_bound_of_continuousOn
    (show ContinuousOn (fun z => z - m) (K:Set E) by fun_prop)
  have hg : Measurable (fun θ : sphere (0:E) 1 => gradient h θ) :=
    (gradient_measurable h).comp measurable_subtype_coe
  refine (hi.const_mul (M^2)).mono' ((((hg.sub measurable_const).norm.pow_const 2).div hm
    ).aestronglyMeasurable) ?_
  filter_upwards [hp,support_hessian_sphere μ alex K] with θ ht hy
  obtain ⟨_,_,_,_,hk,_⟩ := hy
  change 0 < h θ at ht
  change ‖‖gradient h θ - m‖^2 / h θ‖ ≤ M^2 * (ENNReal.ofReal (h θ)⁻¹).toReal
  rw [ENNReal.toReal_ofReal (by positivity),Real.norm_of_nonneg (by positivity),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM _ hk) 2)
    (inv_nonneg.mpr ht.le)

end P21481
