import P21481.RayHeight
import P21481.RayCoefficients
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

def missingRay (e : E) : Set E := {x | ∃ r : ℝ, r ≤ 0 ∧ x = r • e}

theorem ray_direction {a : ℕ} (ha : 0 < a) (he : ‖e‖ = 1)
    {x : E} (hx : x ∉ missingRay e) :
    ∃ z : E, 0 < ⟪e,z⟫ ∧ rayF e a z = rayC e a z • x := by
  let h := ⟪e,x⟫
  let v := x - h • e
  have hv : ⟪e,v⟫ = 0 := by
    simp [v,h,inner_sub_right,real_inner_smul_right,he]
  have hp : 0 < h ∨ 0 < ‖v‖^2 := by
    by_cases hh : 0 < h
    · exact .inl hh
    have hv0 : v ≠ 0 := fun h0 => hx ⟨h,le_of_not_gt hh,sub_eq_zero.mp h0⟩
    exact .inr (by positivity)
  obtain ⟨b,hb,hq⟩ := ray_positive_height (by positivity : 0 < (a:ℝ)) (sq_nonneg _) hp
  let z := v + b • e
  have hz : ⟪e,z⟫ = b := by simp [z,inner_add_right,hv,real_inner_smul_right,he]
  have hn : ‖z‖^2 = ‖v‖^2 + b^2 := by
    rw [show z = v + b • e from rfl,norm_add_sq_real,real_inner_smul_right,
      real_inner_comm e v,hv,norm_smul,Real.norm_of_nonneg hb.le,he]
    ring
  have hr : rayRatio e a z = h-b := by
    rw [rayRatio,hz,hn,div_eq_iff (by positivity)]
    linarith only [hq]
  have hb' : 0 < ⟪e,z⟫ := hz.symm ▸ hb
  refine ⟨z,hb',?_⟩
  rw [rayF,rayD_ratio a hb',hr,← smul_smul,← smul_add]
  congr 1
  unfold z v
  module
end P21481
