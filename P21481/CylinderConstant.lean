import P21481.CylinderLimitUnique
import P21481.OrthogonalCylinderMass
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

noncomputable def cylinderConstant (V : Submodule ℝ E) (J : Set Vᗮ) (k : ℕ) (D : ℝ) :=
  (D*(angularMoment volume V.starProjection.toLinearMap).toReal /
    (volume.real (ball (0:V) 1) * volume.real J))^((k:ℝ)⁻¹) / (1+1/(k:ℝ))

theorem cylinder_constant_pos (V : Submodule ℝ E) {k : ℕ}
    (hv : Module.finrank ℝ V = k) (hk : 2 ≤ k)
    {J : Set Vᗮ} (hj : IsCompact J) (hi : (interior J).Nonempty)
    {D : ℝ} (hd : 0 < D) : 0 < cylinderConstant V J k D := by
  let : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
  have hw : 0 < volume.real (ball (0:V) 1) := inv_pos.mp (ball_density_pos volume)
  have hj' : 0 < volume.real J := ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
    hj.measure_lt_top.ne
  have he : angularMoment volume V.starProjection.toLinearMap =
      (singularRadialMeasure volume).map V.orthogonalProjectionOnto (ball 0 1) := by
    rw [← projected_ball_moment volume V,
      Measure.map_apply V.starProjection.continuous.measurable measurableSet_ball,
      Measure.map_apply V.orthogonalProjectionOnto.continuous.measurable measurableSet_ball]
    congr 1
  obtain ⟨hp,hf⟩ := orthogonal_cylinder_mass volume V (by omega)
  have hm : 0 < (angularMoment volume V.starProjection.toLinearMap).toReal := by
    rw [he]
    exact ENNReal.toReal_pos hp.ne' hf
  unfold cylinderConstant
  positivity

omit [Nontrivial E] in
theorem cylinder_profile_trace (V : Submodule ℝ E) (k : ℕ) (D : ℝ)
    {J : Set Vᗮ} (hj : IsCompact J) (hn : J.Nonempty) :
    Continuous (cylinderProfile V J k D) ∧
    ∀ x, cylinderProfile V J k D (V.starProjection x) =
      cylinderConstant V J k D * ‖V.orthogonalProjectionOnto x‖^(1+1/(k:ℝ)) := by
  have hz : baseSupport J 0 = 0 := by
    apply le_antisymm
    · apply csSup_le (hn.image _)
      rintro _ ⟨p,_,rfl⟩
      simp
    obtain ⟨p,hp⟩ := hn
    simpa using le_baseSupport hj hp (0:Vᗮ)
  constructor
  · exact (continuous_const.mul (V.orthogonalProjectionOnto.continuous.norm.rpow_const
      (fun _ => Or.inr (by positivity)))).add
      ((baseSupport_continuous hj hn).comp Vᗮ.orthogonalProjectionOnto.continuous)
  intro x
  have ho : V.starProjection x ∈ Vᗮᗮ := by
    simp
  unfold cylinderProfile
  rw [Vᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal ho,hz,add_zero]
  change cylinderConstant V J k D *
    ‖V.orthogonalProjectionOnto (V.orthogonalProjectionOnto x : E)‖^(1+1/(k:ℝ)) = _
  rw [V.orthogonalProjectionOnto_mem_subspace_eq_self]

end P21481
