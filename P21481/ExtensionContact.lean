import P21481.Extension
import P21481.Restriction
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}

omit [FiniteDimensional ℝ E] in
theorem ext_contact (hy : y ∈ closure X) :
    slopes (closure X) (dualBall u) y =
      {z ∈ extDomain X u | extQuantile X u z = ⟪y,z⟫ - dualBall u y} := by
  ext z
  constructor
  · intro h
    have hb (w : closure X) : ⟪(w:E),z⟫ - dualBall u w ≤ ⟪y,z⟫ - dualBall u y := by
      have hk := h w w.property
      rw [real_inner_comm _ z,inner_sub_left] at hk
      linarith
    have hz : z ∈ extDomain X u := by
      refine ⟨⟪y,z⟫ - dualBall u y,?_⟩
      rintro _ ⟨w,rfl⟩
      exact hb w
    let : Nonempty (closure X) := ⟨⟨y,hy⟩⟩
    exact ⟨hz,le_antisymm (ciSup_le hb) (ext_lower hz hy)⟩
  intro h w hw
  have hk := ext_lower h.1 hw
  rw [h.2] at hk
  rw [real_inner_comm _ z,inner_sub_left]
  linarith

theorem ext_duality (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hs : ∀ z ∈ ball (0:E) 1, slopes (ball 0 1) u z ⊆ closure X)
    (hx : x ∈ extDomain X u) (hy : y ∈ closure X) :
    y ∈ slopes (extDomain X u) (extQuantile X u) x ↔
      x ∈ slopes (closure X) (dualBall u) y := by
  rw [ext_contact hy]
  constructor
  · intro h
    have hle : dualBall u y ≤ ⟪y,x⟫ - extQuantile X u x := by
      let : Nonempty (ball (0:E) 1) := ⟨⟨0,by simp⟩⟩
      apply ciSup_le
      intro z
      have hh := h z (ball_in_ext X hc z.property)
      rw [ext_agrees hc hs z.property,inner_sub_right] at hh
      linarith
    exact ⟨hx,le_antisymm (by linarith) (ext_lower hx hy)⟩
  intro h z hz
  rw [h.2,inner_sub_right]
  linarith [ext_lower hz hy]
end P21481
