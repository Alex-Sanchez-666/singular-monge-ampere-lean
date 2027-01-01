import P21481.PlanePackedAxis
import P21481.PlanePackedMass
import P21481.PlaneHarmonicFloor
import P21481.AngularMomentBounds
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem plane_moment_log_floor (μ : Measure E) [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = 2) :
    ∃ c > (0:ℝ), ∀ {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d) (k : Fin d)
      (D : E ≃ₗ[ℝ] E), (∀ x, D x = (p.l 0)⁻¹ • LinearMap.adjoint L.toLinearMap x) →
      c * Real.log (p.l 0 / 2 / p.l k) ≤ (angularMoment μ D.toLinearMap).toReal := by
  obtain ⟨c,hc,h⟩ := plane_packed_mass μ hd
  refine ⟨c,hc,?_⟩
  intro L p k D hD
  have hf := (angular_moment_bounds μ D).2
  have hm : Measurable D := D.toContinuousLinearEquiv.continuous.measurable
  rw [moment_as_projected_mass μ D,Measure.map_apply hm measurableSet_ball] at hf ⊢
  let r := p.l 0 / 2 / p.l k
  have hr : 0 < r := div_pos (half_pos (p.pos 0)) (p.pos k)
  have hl := (Real.log_le_log hr (Nat.lt_floor_add_one r).le).trans (plane_harmonic_floor ⌊r⌋₊)
  refine (mul_le_mul_of_nonneg_left hl hc.le).trans
    (h (p.w k) (p.w.norm_eq_one k) ⌊r⌋₊ _ hf ?_)
  intro i hi
  apply plane_packed_axis p k D hD
  exact (le_div_iff₀ (p.pos k)).mp ((Nat.cast_le.mpr hi.le).trans (Nat.floor_le hr.le))
end P21481
