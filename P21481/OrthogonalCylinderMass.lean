import P21481.ProjectedCylinder
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem orthogonal_cylinder_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : Submodule ℝ E) (hk : 2 ≤ Module.finrank ℝ V) :
    let P := (singularRadialMeasure μ).map V.orthogonalProjectionOnto
    0 < P (ball 0 1) ∧ P (ball 0 1) ≠ ∞ := by
  have hpos := hk.trans (Submodule.finrank_le V)
  have : Nontrivial E := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ E)
  have hr : LinearMap.range V.starProjection.toLinearMap = V := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (V.orthogonalProjectionOnto y).property
    intro hx
    refine ⟨x,?_⟩
    change (V.orthogonalProjectionOnto (↑(⟨x,hx⟩ : V) : E) : E) = x
    rw [V.orthogonalProjectionOnto_mem_subspace_eq_self]
  dsimp only
  rw [Measure.map_apply V.orthogonalProjectionOnto.continuous.measurable measurableSet_ball]
  constructor
  · have hs : ball (0:E) 1 ⊆ V.orthogonalProjectionOnto ⁻¹' ball 0 1 := by
      intro x hx
      exact mem_ball_zero_iff.mpr ((V.norm_orthogonalProjectionOnto_apply_le x).trans_lt
        (mem_ball_zero_iff.mp hx))
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [singularRadialMeasure_ball μ one_pos,ENNReal.ofReal_one]
    exact zero_lt_one
  apply ne_top_of_le_ne_top (projected_cylinder_finite μ V.starProjection (by rw [hr]; exact hk) 1)
  apply measure_mono
  intro x hx
  exact mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hx).le
end P21481
