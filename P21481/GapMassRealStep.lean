import P21481.SupportGapLayer
import P21481.OldSectionIncrement
import P21481.GapMeshBound
import P21481.VolumePrimitiveIncrement
import P21481.ProjectionRigidityOfMoment
import P21481.RayCutMoment
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup E] in
theorem gap_mass_real_step {S T : Set E} (μ : Measure E) (hS : MeasurableSet S)
    (hT : μ T ≠ ∞) (hst : S ⊆ T) {X Y : ℝ≥0∞} (hf : X ≠ ∞)
    {s t : ℝ} (h : s < t) (hi : Y ≤ X + ENNReal.ofReal ((t-s)/2) * μ S +
      ENNReal.ofReal (t-s) * μ (T \ S)) :
    Y.toReal ≤ X.toReal + (t-s)/2 * μ.real S + (t-s)*(μ.real T - μ.real S) := by
  have hf₁ : ENNReal.ofReal ((t-s)/2) * μ S ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top_of_subset hst hT)
  have hf₂ : ENNReal.ofReal (t-s) * μ (T \ S) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top_of_subset sdiff_subset hT)
  have hsum := ENNReal.add_ne_top.mpr ⟨hf,hf₁⟩
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsum,hf₂⟩) hi
  rw [ENNReal.toReal_add hsum hf₂,ENNReal.toReal_add hf hf₁,ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (half_pos (sub_pos.mpr h)).le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h.le)] at hh
  rw [← measureReal_sdiff hst hS hT]
  exact hh

end P21481
