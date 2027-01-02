import P21481.C2HessianForm
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open scoped NNReal
variable {F g : E → ℝ} {x : E} {R m : ℝ}

theorem bl_complete_square (hf : ContDiff ℝ 2 F)
    (L : E →ₗ[ℝ] E) (hl : ∀ v, L (fderiv ℝ (gradient F) x v) = v)
    (w v : E) (t : ℝ) :
    2*t*⟪w,v⟫ - lineSecond F x v =
      t^2*⟪w,L w⟫ - lineSecond F x (v - t • L w) := by
  let H := (fderiv ℝ (gradient F) x).toLinearMap
  have h : Function.LeftInverse L H := hl
  have hr : H (L w) = w :=
    h.rightInverse_of_surjective (LinearMap.surjective_of_injective h.injective) w
  obtain ⟨hs,he⟩ := c2_hessian_form (hf.contDiffAt (x:=x))
  have hi : ⟪H v,L w⟫ = ⟪w,v⟫ := by
    rw [show ⟪H v,L w⟫ = ⟪v,H (L w)⟫ from hs v (L w),hr,real_inner_comm]
  rw [← he,← he]
  change 2*t*⟪w,v⟫ - ⟪H v,v⟫ = t^2*⟪w,L w⟫ - ⟪H (v-t • L w),v-t • L w⟫
  rw [map_sub,map_smul,hr,inner_sub_left,real_inner_smul_left,inner_sub_right,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,hi]
  ring

theorem bl_form_nonneg (hf : ContDiff ℝ 2 F)
    (hp : ∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient F) x v,v⟫) (v : E) :
    0 ≤ lineSecond F x v := by
  rw [← (c2_hessian_form (hf.contDiffAt (x:=x))).2]
  by_cases hv : v = 0
  · simp [hv]
  exact (hp v hv).le
end P21481
