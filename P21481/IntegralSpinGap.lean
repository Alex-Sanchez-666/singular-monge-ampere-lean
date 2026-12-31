import P21481.SpinIntegral
import P21481.SpinGap
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ E)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integral_spinGap (μ : Measure E) [μ.IsAddHaarMeasure] (K : NonemptyCompacts E)
    {t : ℝ} (ht : 0 < t) :
    ∫ θ : sphere (0:E) 1, spinGap b (fun z => bodyGain K z 0) t θ ∂μ.toSphere =
      ((k:ℝ)-1) * ∫ θ : sphere (0:E) 1, bodyGain K θ 0 ∂μ.toSphere := by
  have hi (f : E → ℝ) (hf : Continuous f) :
      Integrable (fun θ : sphere (0:E) 1 => f θ) μ.toSphere := by
    rw [← integrableOn_univ]
    exact (hf.comp continuous_subtype_val).continuousOn.integrableOn_compact isCompact_univ
  have hm := bodyGain_rank_continuous K 0
  have hs (i j : Fin k) : Integrable
      (fun θ : sphere (0:E) 1 => bodyGain K (planeSpin b i j t θ) 0) μ.toSphere :=
    hi _ (hm.comp (planeSpin b i j t).continuous_of_finiteDimensional)
  have hr (i : Fin k) := integrable_finsetSum Finset.univ fun j _ => hs i j
  unfold spinGap
  rw [integral_div,integral_sub (integrable_finsetSum Finset.univ fun i _ => hr i)
    ((hi _ hm).const_mul _),integral_const_mul,integral_finsetSum _ fun i _ => hr i]
  simp_rw [integral_finsetSum _ (fun j _ => hs _ j),spin_integral b μ K]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

end P21481
