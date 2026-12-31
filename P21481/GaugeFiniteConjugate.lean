import P21481.SoftPositionMem
import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise

theorem gauge_finite_conjugate (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (hn : 0 < d) (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}}) :
    FiniteConjugate D G := by
  intro x
  obtain ⟨R,hR⟩ := K.isCompact.exists_bound_of_continuousOn
    (show ContinuousOn (fun y => ⟪y,x⟫) (K:Set E) by fun_prop)
  let M := max R 1
  have hM : 1 ≤ M := le_max_right _ _
  have hp : 0 ≤ M := by linarith
  refine ⟨(M+1)*M,?_⟩
  rintro _ ⟨y,rfl⟩
  let t := gauge (K:Set E) (y:E)
  have ht : 0 ≤ t := gauge_nonneg _
  have hu := hR _ (soft_position_mem K hg he one_pos y.property)
  have hv : ⟪(y:E),x⟫ ≤ (t+1)*M := by
    have hw : ⟪(t+1)⁻¹ • (y:E),x⟫ ≤ M :=
      (le_abs_self _).trans (hu.trans (le_max_left _ _))
    rw [real_inner_smul_left,inv_mul_le_iff₀ (by positivity)] at hw
    exact hw
  change ⟪(y:E),x⟫ - G y ≤ _
  rw [hg _ y.property]
  change ⟪(y:E),x⟫ - t^(d+1) ≤ _
  rcases le_total t M with hm | hm
  · exact (sub_le_self _ (pow_nonneg ht _)).trans
      (hv.trans (mul_le_mul_of_nonneg_right (by linarith) hp))
  have hle : M ≤ t^d := hm.trans (le_self_pow₀ (hM.trans hm) hn.ne')
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right hle ht]

end P21481
