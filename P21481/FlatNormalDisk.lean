import P21481.ZeroRayDimension
import P21481.NormalSpan
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {m y z x : E} {s a r : ℝ}

theorem flat_normal_disk (X : Set E) (m : E) :
    ∃ z : E, ∃ a : ℝ, 0 < a ∧ ‖z‖ + a < 1 ∧
      ∀ w : Submodule.span ℝ (outerNormals X m), ‖w‖ ≤ 2*a → z + (w:E) ∈ outerNormals X m := by
  have hc : Convex ℝ (outerNormals X m) := by
    intro x hx y hy c d hc hd _ t ht
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (hx t ht))
      (mul_nonpos_of_nonneg_of_nonpos hd (hy t ht))
  have h0 : (0:E) ∈ ball (0:E) 1 ∩ outerNormals X m :=
    ⟨mem_ball_self one_pos,fun _ _ => by simp⟩
  obtain ⟨z,b,hb,h⟩ := disk_in_span ((convex_ball _ _).inter hc) h0
  rw [normal_span_ball] at h
  have hz := (h 0 (by simp; linarith)).1
  simp only [Submodule.coe_zero,add_zero,mem_ball_zero_iff] at hz
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hb (sub_pos.mpr hz))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ha'
  exact ⟨z,a,ha,by linarith,fun w hw => (h w (by linarith)).2⟩
end P21481
