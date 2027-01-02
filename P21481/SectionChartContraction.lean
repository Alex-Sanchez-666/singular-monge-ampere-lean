import P21481.CutNormalization
import P21481.JohnCoordinates
import P21481.SectionUniformCut
import P21481.SectionUniformInner
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem section_chart_oscillation {T : E ≃ₜ E} {H : ℝ}
    (hH : 0 ≤ H) (hD : D ⊆ ball x r)
    (hf : ∀ y ∈ D, |f y - f x| ≤ H * Real.sqrt ‖y-x‖) :
    ∀ y ∈ T '' D, |f (T.symm y) - f x| ≤ H * Real.sqrt r := by
  rintro _ ⟨y,hy,rfl⟩
  rw [T.symm_apply_apply]
  apply (hf y hy).trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (by rw [← dist_eq_norm]; exact (mem_ball.mp (hD hy)).le)) hH

theorem section_chart_contraction (L : E ≃ₗ[ℝ] E) (c : E)
    (hi : ball (0:E) 1 ⊆ cutChart L c '' D) (he : D ⊆ ball x r) :
    ∀ y z : E, ‖(cutChart L c).symm y - (cutChart L c).symm z‖ ≤
      4*r * ‖y-z‖ := by
  let T := cutChart L c
  have aux (w : E) (hw : w ∈ ball (0:E) 1) : dist (T.symm w) x < r := by
    obtain ⟨t,ht,h⟩ := hi hw
    change T t = w at h
    rw [← h,T.symm_apply_apply]
    exact he ht
  have h0 := aux 0 (mem_ball_self one_pos)
  have hs (y z : E) : T.symm y - T.symm z = L.symm (y-z) := by
    apply L.injective
    rw [map_sub,L.apply_symm_apply]
    have heq (t : E) : L (T.symm t) + c = t := T.apply_symm_apply t
    rw [← add_sub_add_right_eq_sub _ _ c,heq,heq]
  intro y z
  rw [hs]
  by_cases h : y-z = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  let w := (1/(2*‖y-z‖)) • (y-z)
  have hw : w ∈ ball (0:E) 1 := by
    rw [mem_ball_zero_iff,show w = (1/(2*‖y-z‖)) • (y-z) from rfl,
      norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp
    norm_num
  have hd : dist (T.symm w) (T.symm 0) < 2*r := by
    linarith [aux w hw,dist_triangle_right (T.symm w) (T.symm 0) x]
  rw [dist_eq_norm,hs,sub_zero] at hd
  unfold w at hd
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,one_mul] at hd
  linarith [(div_lt_iff₀ (by positivity : 0 < 2*‖y-z‖)).mp hd]
end P21481
