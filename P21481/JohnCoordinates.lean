import P21481.JohnMax
import P21481.JohnUnit
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- John's ellipsoid theorem in normalized coordinates, including the
center estimate when the original convex body contains the origin. -/
theorem john_coordinates {K : Set E} (hk : IsCompact K) (hc : Convex ℝ K)
    (h0 : (0:E) ∈ K) {b : E} {r : ℝ} (hr : 0 < r) (hb : closedBall b r ⊆ K) :
    ∃ L : E ≃ₗ[ℝ] E, ∃ c : E, ‖c‖ ≤ (Module.finrank ℝ E : ℝ) ∧
      closedBall c 1 ⊆ L ⁻¹' K ∧ L ⁻¹' K ⊆ closedBall c (Module.finrank ℝ E : ℝ) := by
  obtain ⟨a,L,hi,hm⟩ := max_inscribed_map hk hr hb
  let S := {z : E | a + L z ∈ K}
  have hs : Convex ℝ S := by
    intro x hx y hy s t hs ht hst
    change a + L (s • x + t • y) ∈ K
    rw [map_add,map_smul,map_smul]
    have h := hc (show a + L x ∈ K from hx) (show a + L y ∈ K from hy) hs ht hst
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hst,one_smul] at h
    exact h
  have hb' : closedBall (0:E) 1 ⊆ S := by
    intro z hz
    exact hi z (by simpa using hz)
  have ho := john_unit hs hb' (by
    intro y F hF
    have H := hm (a + L y) (L.toLinearMap.comp F) (by
      intro z hz
      change a + L y + L (F z) ∈ K
      rw [add_assoc,← map_add]
      exact hF z hz)
    rw [LinearMap.det_comp,abs_mul] at H
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact H) (volumeFactor_pos L))
  let c := L.symm a
  have he (z : E) : z - c ∈ S ↔ z ∈ L ⁻¹' K := by
    simp [S,c]
  have he' : L ⁻¹' K ⊆ closedBall c (Module.finrank ℝ E : ℝ) := by
    intro z hz
    simpa [mem_closedBall,dist_eq_norm] using ho ((he z).mpr hz)
  refine ⟨L,c,?_,?_,he'⟩
  · simpa using he' (show (0:E) ∈ L ⁻¹' K by simpa using h0)
  intro z hz
  apply (he z).mp
  exact hb' (by simpa [mem_closedBall,dist_eq_norm] using hz)
end P21481
