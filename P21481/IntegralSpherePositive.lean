import P21481.IntegralSphereLinear
import P21481.AngularSquareSplit
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Nontrivial E]

theorem integral_sphere_positive (μ : Measure E) [μ.IsAddHaarMeasure] {h : E → ℝ}
    (hc : Continuous h) (hp : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, 0 < h θ) :
    0 < ∫ θ : sphere (0:E) 1, h θ ∂μ.toSphere := by
  have hh : Integrable (fun θ : sphere (0:E) 1 => h θ) μ.toSphere := by
    rw [← integrableOn_univ]
    exact (hc.comp continuous_subtype_val).continuousOn.integrableOn_compact isCompact_univ
  have hn : 0 ≤ᵐ[μ.toSphere] (fun θ : sphere (0:E) 1 => h θ) :=
    hp.mono fun _ ht => ht.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hh).mp he.symm
  let : Nonempty (sphere (0:E) 1) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨θ,ht,hu⟩ := (hp.and hz).exists
  exact ht.ne' hu

end P21481
