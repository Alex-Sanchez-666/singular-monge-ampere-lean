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

theorem projected_punctured_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : Submodule ℝ E) [Nontrivial V] :
    let A := V.subtype '' (ball (0:V) 1 \ {0})
    MeasurableSet A ∧ (singularRadialMeasure μ).map V.starProjection A =
      (singularRadialMeasure μ).map V.starProjection (ball (0:E) 1) := by
  intro A
  have he : A = ((V : Set E) ∩ ball 0 1) \ {0} := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
      refine ⟨⟨y.property,?_⟩,fun h => hy' (Subtype.ext h)⟩
      exact mem_ball_zero_iff.mpr (mem_ball_zero_iff.mp hy)
    rintro ⟨⟨hx,hx'⟩,hne⟩
    refine ⟨⟨x,hx⟩,⟨mem_ball_zero_iff.mpr (mem_ball_zero_iff.mp hx'),?_⟩,rfl⟩
    intro h
    exact hne (congrArg V.subtype (show (⟨x,hx⟩ : V) = 0 from h))
  rw [he]
  have hm : MeasurableSet ((V : Set E) ∩ ball 0 1) :=
    V.closed_of_finiteDimensional.measurableSet.inter measurableSet_ball
  let K := LinearMap.ker V.starProjection.toLinearMap
  have hk : K ≠ ⊤ := by
    obtain ⟨v,hv⟩ := exists_ne (0:V)
    intro h
    have h0 : (v:E) ∈ K := by rw [h]; trivial
    change V.starProjection v = 0 at h0
    rw [V.starProjection_eq_self_iff.mpr v.property] at h0
    exact hv (Subtype.ext h0)
  have hz : (singularRadialMeasure μ).map V.starProjection {0} = 0 := by
    rw [Measure.map_apply V.starProjection.continuous.measurable (measurableSet_singleton _)]
    exact (show singularRadialMeasure μ ≪ μ from withDensity_absolutelyContinuous _ _)
      (Measure.addHaar_submodule μ K hk)
  refine ⟨hm.diff (measurableSet_singleton _),?_⟩
  rw [measure_sdiff_null hz,Measure.map_apply V.starProjection.continuous.measurable hm,
    Measure.map_apply V.starProjection.continuous.measurable measurableSet_ball]
  congr 1
  ext x
  exact ⟨fun h => h.2,fun h => ⟨V.starProjection_apply_mem _,h⟩⟩

end P21481
