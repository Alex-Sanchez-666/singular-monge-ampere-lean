import Mathlib.Tactic.Module
import P21481.JohnCoordinates
import P21481.VolumeFactor
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


theorem symmetric_john {K : Set E} (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (0:E) ∈ interior K) (he : ∀ x ∈ K, -x ∈ K) :
    ∃ L : E ≃ₗ[ℝ] E, closedBall (0:E) 1 ⊆ L ⁻¹' K ∧
      L ⁻¹' K ⊆ closedBall (0:E) (2*(Module.finrank ℝ E : ℝ)) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨L,c,hc',h1,h2⟩ := john_coordinates hk hc (interior_subset hi)
    (half_pos hr) ((closedBall_subset_ball (half_lt_self hr)).trans hb)
  refine ⟨L,?_,?_⟩
  · intro x hx
    have ha : L (c+x) ∈ K := h1 (by simpa [mem_closedBall,dist_eq_norm] using hx)
    have hb' : L (c-x) ∈ K := h1 (by
      rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
      simpa using hx)
    have h := hc ha (he _ hb') (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [map_add,map_sub,show (1/2:ℝ) • (L c + L x) + (1/2:ℝ) • -(L c - L x) = L x by module] at h
    exact h
  intro x hx
  have ht := mem_closedBall.mp (h2 hx)
  rw [mem_closedBall]
  have hh := dist_triangle x c 0
  rw [dist_zero_right c] at hh
  linarith

end P21481
