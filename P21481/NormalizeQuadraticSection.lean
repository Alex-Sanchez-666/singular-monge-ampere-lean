import P21481.RadialAnnulusQuadratic
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normalize_quadratic_section {h : ℝ} (hh : 0 < h)
    (x : E) (T : E ≃ₗ[ℝ] E) {m : ℝ} (hm : 0 < m) {S : Set E}
    (hi : {y | m/2*‖T (y-x)‖^2 < 3/4*h} ⊆ S)
    (ho : S ⊆ {y | m/2*‖T (y-x)‖^2 < 3/2*h}) :
    ∃ L : E ≃ₗ[ℝ] E, (∀ v, (3/4*h)*‖L v‖^2 = m/2*‖T v‖^2) ∧
      ball (0:E) 1 ⊆ (fun y => L (y-x)) '' S ∧
      (fun y => L (y-x)) '' S ⊆ ball (0:E) (3/2) := by
  let s := Real.sqrt ((m/2)/(3/4*h))
  have hs : 0 < s := by unfold s; positivity
  let L := T.trans (LinearEquiv.smulOfNeZero ℝ E s hs.ne')
  have he (v) : (3/4*h)*‖L v‖^2 = m/2*‖T v‖^2 := by
    change (3/4*h)*‖s • T v‖^2 = _
    rw [norm_smul,Real.norm_of_nonneg hs.le,mul_pow,← mul_assoc]
    unfold s
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨L,he,?_,?_⟩
  · intro z hz
    have hr := mem_ball_zero_iff.mp hz
    refine ⟨L.symm z + x,hi ?_,by simp⟩
    change m/2*‖T (L.symm z+x-x)‖^2 < _
    rw [← he,add_sub_cancel_right,L.apply_symm_apply]
    exact mul_lt_of_lt_one_right (by positivity) (by nlinarith [norm_nonneg z])
  · rintro _ ⟨y,hy,rfl⟩
    have hr : m/2*‖T (y-x)‖^2 < 3/2*h := ho hy
    rw [← he] at hr
    apply mem_ball_zero_iff.mpr
    by_contra! hn
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/2) hn 2) hh.le
    linarith

end P21481
