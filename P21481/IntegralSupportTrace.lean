import P21481.SupportSphericalTrace
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem integral_support_trace (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E) :
    let h := fun x => bodyGain K x 0
    ∃ T : E → ℝ, Measurable T ∧ (∀ x, 0 ≤ T x) ∧
      Integrable (fun θ : sphere (0:E) 1 => T θ) μ.toSphere ∧
      (∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere,
        ∃ H : E →L[ℝ] E, SecondExpansion h (θ:E) (gradient h θ) H ∧
          T θ = LinearMap.trace ℝ E H.toLinearMap) ∧
      ∫ θ : sphere (0:E) 1, T θ ∂μ.toSphere ≤
        ((Module.finrank ℝ E:ℝ)-1) * ∫ θ : sphere (0:E) 1, h θ ∂μ.toSphere := by
  intro h
  obtain ⟨T,hm,ha,hb⟩ := support_spherical_trace μ alex K
  have he : AEMeasurable (fun θ : sphere (0:E) 1 => T θ) μ.toSphere :=
    (hm.comp measurable_subtype_coe).aemeasurable
  have hf := ne_of_lt (hb.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨fun x => (T x).toReal,hm.ennreal_toReal,fun _ => ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top he hf,?_,?_⟩
  · filter_upwards [ha] with θ ht
    obtain ⟨H,hH,ht,hn⟩ := ht
    exact ⟨H,hH,by rw [ht,ENNReal.toReal_ofReal hn]⟩
  · have hp : 0 ≤ ((Module.finrank ℝ E:ℝ)-1) *
        ∫ θ : sphere (0:E) 1, h θ ∂μ.toSphere := by
      unfold h
      rw [← integral_spinGap (stdOrthonormalBasis ℝ E) μ K one_pos]
      exact integral_nonneg fun θ => spinGap_nonneg _ K _ θ
    rw [integral_toReal he (ae_lt_top (hm.comp measurable_subtype_coe) hf)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hp)

end P21481
