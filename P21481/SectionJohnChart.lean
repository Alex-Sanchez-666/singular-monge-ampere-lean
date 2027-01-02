import P21481.CutNormalization
import P21481.JohnCoordinates
import P21481.SectionUniformCut
import P21481.SectionUniformInner
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

theorem section_john_chart (ho : IsOpen D) (hd : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hx : x ∈ D) :
    ∃ (L : E ≃ₗ[ℝ] E) (c : E), ball (0:E) 1 ⊆ cutChart L c '' D ∧
      cutChart L c '' D ⊆ closedBall 0 (Module.finrank ℝ E : ℝ) := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨a,L,hi,hm⟩ := max_inscribed_map hd.isCompact_closure hr (hb.trans subset_closure)
  let S := {z : E | a + L z ∈ closure D}
  have hs : Convex ℝ S := by
    intro w hw y hy s t h₁ h₂ hst
    change a + L (s • w + t • y) ∈ closure D
    rw [map_add,map_smul,map_smul]
    have hh := hc.closure (show a + L w ∈ closure D from hw)
      (show a + L y ∈ closure D from hy) h₁ h₂ hst
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hst,one_smul] at hh
    exact hh
  have hi' : closedBall (0:E) 1 ⊆ S := fun z hz => hi z (by simpa using hz)
  have he := john_unit hs hi' (by
    intro y F hF
    have H := hm (a + L y) (L.toLinearMap.comp F) (by
      intro z hz
      change a + L y + L (F z) ∈ closure D
      rw [add_assoc,← map_add]
      exact hF z hz)
    rw [LinearMap.det_comp,abs_mul] at H
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact H) (volumeFactor_pos L))
  let T := cutChart L.symm (-L.symm a)
  have eq : T '' closure D = S := by
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      change a + L (L.symm w + -L.symm a) ∈ closure D
      simpa [map_add,add_comm,add_left_comm,add_assoc] using hw
    intro hy
    refine ⟨a + L y,hy,?_⟩
    change L.symm (a + L y) + -L.symm a = y
    simp [add_comm,add_assoc]
  refine ⟨L.symm,-L.symm a,?_,(image_mono subset_closure).trans (eq.subset.trans he)⟩
  have hn : (interior D).Nonempty := by rw [ho.interior_eq]; exact ⟨x,hx⟩
  have h : ball (0:E) 1 ⊆ interior (T '' closure D) := by
    rw [eq]
    exact ball_subset_interior_closedBall.trans (interior_mono hi')
  rwa [← T.image_interior,hc.interior_closure_eq_interior_of_nonempty_interior hn,ho.interior_eq] at h
end P21481
