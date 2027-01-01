import P21481.CylinderExactSplit
import P21481.ModelRadialMass
import P21481.NormalizeDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

theorem orthogonal_rectangle_volume (V : Submodule ℝ E) (A : Set V) (B : Set Vᗮ) :
    volume {p : E | V.orthogonalProjectionOnto p ∈ A ∧ Vᗮ.orthogonalProjectionOnto p ∈ B} =
      volume A * volume B := by
  let e := (V.prodEquivOfIsCompl _ V.isCompl_orthogonal).symm.toContinuousLinearEquiv
  have he : MeasurePreserving e := by
    exact (WithLp.volume_preserving_ofLp V Vᗮ).comp V.orthogonalDecomposition.measurePreserving
  have hm := e.toHomeomorph.measurableEmbedding
  have hh := hm.map_apply (μ:=volume) (A ×ˢ B)
  change (volume.map e) (A ×ˢ B) = volume (e ⁻¹' (A ×ˢ B)) at hh
  rw [he.map_eq,Measure.volume_eq_prod,Measure.prod_prod] at hh
  rw [hh]
  apply congrArg (volume : Measure E)
  ext x
  have hx : e x = (V.orthogonalProjectionOnto x,Vᗮ.orthogonalProjectionOnto x) := by
    exact congrArg WithLp.ofLp (V.orthogonalDecomposition_apply x)
  rw [mem_preimage,hx]
  rfl

end P21481
