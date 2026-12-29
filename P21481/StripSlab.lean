import P21481.StripData
import P21481.Slab
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}
variable {v : OrthonormalBasis (Fin d) ℝ E} {K : Set E} {M : ℝ} (s : StripData v k M K)

include s in
theorem strip_support_norm (hi : closedBall (0:E) 1 ⊆ K) : ‖s.p‖ ≤ M := by
  by_cases hz : s.p = 0
  · simpa [hz] using s.support 0 (hi (mem_closedBall_self zero_le_one))
  have hp := norm_pos_iff.mpr hz
  have hh := s.support (‖s.p‖⁻¹ • s.p) (hi (by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_cancel₀ hp.ne']))
  rwa [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
    inv_mul_cancel₀ hp.ne',one_mul] at hh

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

include s in
theorem strip_slab (hk : k < d) (hM : 0 < M) {R : ℝ} (hR : 0 < R)
    (hb : ∀ x ∈ K, ‖x‖ ≤ R) :
    μ.real K ≤ (5 ^ Module.finrank ℝ E * μ.real (ball (0:E) 1)) * (M+R*‖s.p‖) *
      R ^ (Module.finrank ℝ E - 1) := by
  let i : Fin d := ⟨k,hk⟩
  have hr : 1 ≤ ‖s.r i‖ := by
    have h := real_inner_le_norm (v i) (s.r i)
    rw [s.lift i le_rfl _ (short_axis_mem v le_rfl),real_inner_self_eq_norm_sq,v.norm_eq_one,
      one_pow,one_mul] at h
    exact h
  have hp := zero_lt_one.trans_le hr
  have he : ‖‖s.r i‖⁻¹ • s.r i‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  apply slab_haar μ he hR (by positivity)
  intro x hx
  refine ⟨by linarith [hb x hx],?_⟩
  rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hp),real_inner_comm]
  apply (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hr)).trans
  apply (s.width x hx i le_rfl).trans
  have hh := (abs_real_inner_le_norm x s.p).trans
    (mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _))
  linarith [(abs_le.mp hh).1]
end P21481
