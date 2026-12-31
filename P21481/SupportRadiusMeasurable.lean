import P21481.LimitFunctionalAC
import P21481.ConcaveRightDerivative
import P21481.LimitSupportConcave
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem supportRadius_measurable (B : ℝ → NonemptyCompacts E)
    (hc : ∀ θ, ConcaveOn ℝ (Ioi 0) (fun t => bodyGain (B t) θ 0)) {v : ℝ} (hv : 0 < v) :
    Measurable (supportRadius B v) := by
  obtain ⟨w,_,hw,hlim⟩ := exists_seq_strictAnti_tendsto v
  have ht : Tendsto w atTop (𝓝[>] v) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hw⟩
  let F := fun (i : ℕ) (θ : E) => slope (fun t => bodyGain (B t) θ 0) v (w i)
  have hm (i : ℕ) : Measurable (F i) := by
    simp only [F,slope_def_field]
    exact ((bodyGain_rank_continuous _ _).measurable.sub
      (bodyGain_rank_continuous _ _).measurable).div measurable_const
  have hd : Measurable (fun θ => derivWithin (fun t => bodyGain (B t) θ 0) (Ioi v) v) := by
    apply measurable_of_tendsto_metrizable hm
    apply tendsto_pi_nhds.mpr
    intro θ
    exact ((hasDerivWithinAt_iff_tendsto_slope' (show v ∉ Ioi v by simp)).mp
      (concave_right_derivative (hc θ) hv)).comp ht
  exact hd.ennreal_ofReal.inv

end P21481
