import P21481.InteriorTiltSlopes
import P21481.HalfSectionSecant
import P21481.PairedCoordinates
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


omit [FiniteDimensional ℝ E] in
theorem paired_section_slopes {D S : Set E} {u : E → ℝ} {h M : ℝ}
    (hc : ConvexOn ℝ D u) (hu : ContinuousOn u (closure S))
    (hb : IsCompact (closure S)) (hs : S ⊆ D) (hv : Convex ℝ S)
    (hz : (0:E) ∈ S) (h0 : u 0 = 0) (hh : 0 < h)
    (hn : ∀ x ∈ D, 0 ≤ u x) (hle : ∀ x ∈ S, u x ≤ h)
    (hf : ∀ z ∈ frontier S, h ≤ u z)
    (L T : E ≃ₗ[ℝ] E) (hp : ∀ x y : E, ⟪L y,T x⟫ = h * ⟪y,x⟫)
    (hm : 0 < M) (hi : closedBall (0:E) 1 ⊆ L ⁻¹' closure S)
    (ho : L ⁻¹' closure S ⊆ closedBall (0:E) M) :
    T '' closedBall (0:E) (1/(2*M)) ⊆ slopeImage D u S ∧
      slopeImage D u ((1/2:ℝ) • S) ⊆ T '' closedBall (0:E) 2 := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    apply interior_tilt_slopes hc hu hb hs hz h0 hh hf
    intro z hz'
    obtain ⟨y,rfl⟩ := L.surjective z
    have hy := mem_closedBall.mp (ho (show y ∈ L ⁻¹' closure S from hz'))
    rw [dist_zero_right] at hy
    rw [mem_closedBall,dist_zero_right] at hx
    rw [real_inner_comm,hp]
    have hxy := (real_inner_le_norm y x).trans
      (mul_le_mul hy hx (norm_nonneg _) hm.le)
    rw [show M * (1/(2*M)) = 1/2 by field_simp] at hxy
    linarith [mul_le_mul_of_nonneg_left hxy hh.le]
  intro p hq
  obtain ⟨x,rfl⟩ := T.surjective p
  refine ⟨x,?_,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  have hy : ‖x‖⁻¹ • x ∈ closedBall (0:E) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hx'.ne']
  have ht := half_section_secant hs hv hz hn hle hq (L _) (hi hy)
  rw [real_inner_comm,hp,real_inner_smul_left,real_inner_self_eq_norm_sq,
    pow_two,← mul_assoc ‖x‖⁻¹,inv_mul_cancel₀ hx'.ne',one_mul] at ht
  exact le_of_mul_le_mul_left (by linarith) hh

end P21481
