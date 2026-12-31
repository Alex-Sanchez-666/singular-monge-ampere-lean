import P21481.IntegralSphereLinear
import P21481.AngularSquareSplit
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem angular_variance_comparison (μ : Measure E) [μ.IsAddHaarMeasure]
    {d : ℕ} (hd : 1 < d) (hk : Module.finrank ℝ E ≤ d)
    (h : E → ℝ) (Y : E → E) (m : E) (hc : Continuous h)
    (hi : 0 < ∫ θ : sphere (0:E) 1, h θ ∂μ.toSphere)
    (ha : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, 0 < h θ ∧ ⟪(θ:E),Y θ⟫ = h θ)
    (hv : Integrable (fun θ : sphere (0:E) 1 => ‖Y θ - m‖^2 / h θ) μ.toSphere)
    (hl : ((d:ℝ)-1) * (∫ θ : sphere (0:E) 1, ‖Y θ - m‖^2 / h θ ∂μ.toSphere) ≤
      ((Module.finrank ℝ E:ℝ)-1) * ∫ θ : sphere (0:E) 1, h θ ∂μ.toSphere) :
    Module.finrank ℝ E = d ∧
      ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, Y θ - h θ • (θ:E) = m := by
  let g := fun θ : sphere (0:E) 1 => h θ - 2 * ⟪(θ:E),m⟫
  have hh : Integrable (fun θ : sphere (0:E) 1 => h θ) μ.toSphere := by
    rw [← integrableOn_univ]
    exact (hc.comp continuous_subtype_val).continuousOn.integrableOn_compact isCompact_univ
  have hm : Integrable (fun θ : sphere (0:E) 1 => ⟪(θ:E),m⟫) μ.toSphere := by
    rw [← integrableOn_univ]
    exact (show Continuous (fun θ : sphere (0:E) 1 => ⟪(θ:E),m⟫) by fun_prop
      ).continuousOn.integrableOn_compact isCompact_univ
  have hg : Integrable g μ.toSphere := hh.sub (hm.const_mul 2)
  have he : ∫ θ, g θ ∂μ.toSphere = ∫ θ : sphere (0:E) 1, h θ ∂μ.toSphere := by
    unfold g
    rw [integral_sub hh (hm.const_mul 2),integral_const_mul,integral_sphere_linear,mul_zero,sub_zero]
  have hle : g ≤ᵐ[μ.toSphere] (fun θ => ‖Y θ - m‖^2 / h θ) := by
    filter_upwards [ha] with θ ht
    rw [angular_square_split m (by simp) ht.2 ht.1]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) ht.1.le)
  obtain ⟨hdim,heq⟩ := angular_dimension_eq hd hk hi
    (he.ge.trans (integral_mono_ae hg hv hle)) hl le_rfl
  refine ⟨hdim,?_⟩
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun _ ht => sub_nonneg.mpr ht) (hv.sub hg)).mp
    (by rw [integral_sub hv hg,he,heq,sub_self])
  filter_upwards [ha,hz] with θ ht hu
  change ‖Y θ - m‖^2 / h θ - (h θ - 2 * ⟪(θ:E),m⟫) = 0 at hu
  rw [angular_square_split m (by simp) ht.2 ht.1,add_sub_cancel_left] at hu
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((div_eq_zero_iff.mp hu).resolve_right ht.1.ne')))

end P21481
