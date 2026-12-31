import P21481.ProjectedEquation
import P21481.DyadicRoundSections
import P21481.PlateauScale
import P21481.ScalarRoundLimit
import P21481.ScalarPlateauLimits
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Extend only for interoperability with lemmas indexed by all real heights. -/
noncomputable def positiveFamily {X : Type*} (f : Ioi (0:ℝ) → X) (v : ℝ) : X :=
  if h : 0 < v then f ⟨v,h⟩ else f ⟨1,show (0:ℝ) < 1 by norm_num⟩

theorem positiveFamily_apply {X : Type*} (f : Ioi (0:ℝ) → X) {v : ℝ} (hv : 0 < v) :
    positiveFamily f v = f ⟨v,hv⟩ := by unfold positiveFamily; rw [dite_eq_left hv]

theorem positiveFamily_limit {X : Type*} [MetricSpace X]
    {A : ℕ → Ioi (0:ℝ) → X} {B : Ioi (0:ℝ) → X}
    (h : TendstoLocallyUniformly A B atTop) :
    TendstoLocallyUniformlyOn (fun i => positiveFamily (A i)) (positiveFamily B) atTop (Ioi 0) := by
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  have he (f : Ioi (0:ℝ) → X) : positiveFamily f ∘ ((↑) : Ioi (0:ℝ) → ℝ) = f :=
    funext fun v => positiveFamily_apply f v.property
  change TendstoLocallyUniformly (fun i => positiveFamily (A i) ∘ ((↑) : Ioi (0:ℝ) → ℝ)) _ atTop
  simp only [he]
  exact h

theorem positiveFamily_right {X : Type*} [MetricSpace X] {B : Ioi (0:ℝ) → X} (h : Continuous B)
    (v : ℝ) (hv : 0 < v) : Tendsto (positiveFamily B) (𝓝[>] v) (𝓝 (positiveFamily B v)) := by
  have hc : ContinuousOn (positiveFamily B) (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (Ioi (0:ℝ)).domRestrict (positiveFamily B) = B :=
      funext fun v => positiveFamily_apply B v.property
    rw [he]
    exact h
  exact (hc.continuousAt (isOpen_Ioi.mem_nhds hv)).tendsto.mono_left nhdsWithin_le_nhds

end P21481
