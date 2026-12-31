import P21481.OpenConjugateRange
import P21481.FiberPush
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


theorem weighted_conjugate_mass (ν : Measure E) [ν.IsAddHaarMeasure]
    {D : Set E} {G : E → ℝ} (ho : IsOpen D) (hc : ConvexOn ℝ D G)
    (hb : FiniteConjugate D G) {w : E → ℝ≥0∞} (hw : Measurable w)
    (hz : ∀ y ∉ D, w y = 0) {d : ℝ≥0∞}
    (hl : (ν.withDensity w).map (gradient G) = d • singularRadialMeasure ν)
    {S : Set E} (hs : MeasurableSet S) :
    ν.withDensity w (slopeImage univ (openConjugate D G) S ∩ D) =
      d * singularRadialMeasure ν S := by
  have hp : ∀ᵐ y ∂ν.withDensity w, y ∈ D :=
    (ae_withDensity_iff hw).mpr (Eventually.of_forall fun y h =>
      Classical.byContradiction fun hn => h (hz y hn))
  have hd := ae_diff_convex_interior ν hc
  rw [ho.interior_eq] at hd
  have ha : ν.withDensity w ≪ ν := withDensity_absolutelyContinuous _ _
  rw [← smul_eq_mul,← Measure.smul_apply,← hl,Measure.map_apply (gradient_measurable G) hs]
  apply measure_congr
  filter_upwards [hp,ha.ae_le hd] with y hy h
  apply propext
  constructor
  · rintro ⟨⟨x,hx,hxy⟩,_⟩
    change gradient G y ∈ S
    rwa [gradient_eq_slope ho hy (h hy) ((open_conjugate_iff hb ho hc hy).mp hxy)]
  intro hx
  exact ⟨⟨gradient G y,hx,(open_conjugate_pair hb hy (gradient_slope ho hc hy (h hy))).2⟩,hy⟩

end P21481
