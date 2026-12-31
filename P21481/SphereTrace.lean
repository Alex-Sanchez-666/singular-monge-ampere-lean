import P21481.SpinGap
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ E)

variable [FiniteDimensional ℝ E]

theorem spinGap_continuous (K : NonemptyCompacts E) (t : ℝ) :
    Continuous (spinGap b (fun z => bodyGain K z 0) t) := by
  have h := bodyGain_rank_continuous K 0
  have hs (i j : Fin k) : Continuous (fun x => bodyGain K (planeSpin b i j t x) 0) :=
    h.comp (planeSpin b i j t).continuous_of_finiteDimensional
  unfold spinGap
  exact ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    hs i j).sub (continuous_const.mul h)).div_const _

noncomputable def sphereTrace (K : NonemptyCompacts E) (x : E) : ℝ≥0∞ :=
  liminf (fun n : ℕ => ENNReal.ofReal (spinGap b (fun z => bodyGain K z 0)
    (1 / (n+1:ℝ)) x)) atTop

theorem sphereTrace_measurable [MeasurableSpace E] [BorelSpace E] (K : NonemptyCompacts E) :
    Measurable (sphereTrace b K) :=
  Measurable.liminf fun n => (spinGap_continuous b K (1 / (n+1:ℝ))).measurable.ennreal_ofReal

end P21481
