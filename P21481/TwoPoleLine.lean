import P21481.TwoPoleLaw
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace

omit [FiniteDimensional ℝ E] in
theorem two_pole_line (e : E) :
    twoPoleLaw e = (2:ℝ≥0∞)⁻¹ • (volume : Measure ℝ).map (fun r : ℝ => r • e) := by
  let L := fun r : ℝ => r • e
  have hm : Measurable L := by unfold L; fun_prop
  have hn : (volume.restrict (Ioi (0:ℝ))).map Neg.neg = volume.restrict (Iio 0) := by
    have he := measurableEmbedding_neg.restrict_map (volume : Measure ℝ) (Iio 0)
    rw [Measure.map_neg_eq_self] at he
    simpa [show Neg.neg ⁻¹' Iio (0:ℝ) = Ioi 0 by ext; simp] using he.symm
  have hh : volume.restrict (Ioi (0:ℝ)) + volume.restrict (Iio 0) = volume := by
    rw [restrict_Iio_eq_restrict_Iic,← compl_Ioi]
    exact Measure.restrict_add_restrict_compl measurableSet_Ioi
  have he : (volume.restrict (Iio (0:ℝ))).map L =
      (volume.restrict (Ioi (0:ℝ))).map (fun r : ℝ => -(r • e)) := by
    rw [← hn,Measure.map_map hm measurable_neg]
    simp [L,Function.comp_def]
  have ht := congrArg (Measure.map L) hh
  rw [Measure.map_add _ _ hm,he] at ht
  exact congrArg (fun μ : Measure E => (2:ℝ≥0∞)⁻¹ • μ) ht

end P21481
