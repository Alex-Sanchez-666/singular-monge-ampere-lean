import P21481.PlaneSpinNorm
import P21481.SphereOrthogonalPreserving
import P21481.PlaneSpin
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ E)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem spin_integral (μ : Measure E) [μ.IsAddHaarMeasure] (K : NonemptyCompacts E)
    (i j : Fin k) (t : ℝ) :
    ∫ θ : sphere (0:E) 1, bodyGain K (planeSpin b i j t θ) 0 ∂μ.toSphere =
      (1+t^2) * ∫ θ : sphere (0:E) 1, bodyGain K θ 0 ∂μ.toSphere := by
  let R := (1+t^2)⁻¹ • planeSpin b i j t
  have hp : 0 < 1+t^2 := by positivity
  have hr (x : E) : ‖R x‖ = ‖x‖ := by
    simp only [R,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      planeSpin_norm,inv_mul_cancel_left₀ hp.ne']
  let T := fun θ : sphere (0:E) 1 => (⟨R θ,by simp [hr]⟩ : sphere (0:E) 1)
  have ht : MeasurePreserving T μ.toSphere μ.toSphere := sphere_orthogonal_preserving μ R hr
  have hm : Measurable (fun θ : sphere (0:E) 1 => bodyGain K θ 0) :=
    (bodyGain_rank_continuous K 0).measurable.comp measurable_subtype_coe
  have he := integral_map (μ := μ.toSphere) ht.measurable.aemeasurable hm.aestronglyMeasurable
  rw [ht.map_eq] at he
  rw [he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  have h := bodyGain_radial K (R θ) hp.le 0
  have hu : (1+t^2) • R θ = planeSpin b i j t θ := smul_inv_smul₀ hp.ne' _
  rw [hu,sub_zero] at h
  exact h

end P21481
