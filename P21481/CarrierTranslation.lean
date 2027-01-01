import P21481.CylinderRestriction
import P21481.OpenConjugate
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem carrier_translation {H : E → ℝ} (hc : ConvexOn ℝ univ H)
    (h0 : H 0 = 0) (hn : ∀ x, 0 ≤ H x) (V : Submodule ℝ E)
    (hf : FiniteConjugate (V : Set E) H)
    (hs : ∀ z ∈ Vᗮ, ∀ t : ℝ, 0 < t → H (t • z) ≤ t * H z)
    {p v : E} (hp : p ∈ dualEffective H) (hv : v ∈ V) :
    p + v ∈ closure (dualEffective H) := by
  by_contra h
  obtain ⟨g,b,hg,hb⟩ := geometric_hahn_banach_closed_point (dualEffective_convex H).closure
    isClosed_closure h
  let w := (InnerProductSpace.toDual ℝ E).symm g
  have he (x : E) : ⟪x,w⟫ = g x := by
    rw [real_inner_comm w x,InnerProductSpace.toDual_symm_apply]
  rw [map_add] at hb
  have hpos : 0 < g v := by linarith [hg p (subset_closure hp)]
  let z := V.starProjection w - w
  have hz : z ∈ Vᗮ := by
    simpa [z] using Vᗮ.neg_mem (V.sub_starProjection_mem_orthogonal w)
  let a := (b + H z + 1) / g v
  have ha : ⟪V.starProjection w,a • v⟫ = b + H z + 1 := by
    rw [real_inner_smul_right,V.inner_starProjection_left_eq_right,
      V.starProjection_eq_self_iff.mpr hv,real_inner_comm v w,he]
    exact div_mul_cancel₀ _ hpos.ne'
  let C := openConjugate (V : Set E) H (a • v)
  let t := max 0 (2*C) + 1
  have ht : 0 < t := by unfold t; linarith [le_max_left (0:ℝ) (2*C)]
  have ht' : 2*C < t := by unfold t; linarith [le_max_right (0:ℝ) (2*C)]
  obtain ⟨q,hq⟩ := slopes_nonempty isOpen_univ hc (mem_univ (t • w))
  have hmem : q ∈ dualEffective H := ⟨max (‖t • w‖*‖q‖) t,ht.trans_le (le_max_right _ _),
    sectionAt_mono (le_max_left _ _) (slope_mem_section hq (hn _))⟩
  have hu := hq 0 (mem_univ _)
  rw [zero_sub,inner_neg_right,real_inner_smul_right,he,h0] at hu
  have hm := hc.2 (mem_univ (t • w)) (mem_univ (t • z)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← smul_add,← smul_add,show w + z = V.starProjection w by unfold z; abel,
    smul_eq_mul,smul_eq_mul] at hm
  have hl := open_conjugate_lower hf (a • v)
    (V.smul_mem (1/2:ℝ) (V.smul_mem t (V.starProjection_apply_mem w)))
  rw [real_inner_smul_left,real_inner_smul_left,ha] at hl
  unfold C at ht'
  linarith only [ht',hl,hm,hs z hz t ht,hu,mul_lt_mul_of_pos_left (hg q (subset_closure hmem)) ht]

end P21481
