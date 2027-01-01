import P21481.PlaneMomentScales
open Filter
namespace P21481

theorem plane_moment_floor {q : ℝ → ℝ} (hm : Monotone q) (hq : Continuous q)
    (hp : PlaneRayGrowth q) (hn : PlaneRayGrowth (fun x => -q (-x)))
    {B : ℝ} (hb : 0 < B) (hl : ∀ᶠ P in atTop, P ≤ B*q P*Real.log P) :
    ∃ c > (0:ℝ), ∀ᶠ P in atTop, c ≤ Real.log P*planeA q P := by
  obtain ⟨C,h⟩ := (plane_axial_pair hm hq hp hn).2
  obtain ⟨_,_,ha⟩ := plane_moment_scales hm hq hp hn
  let D := max 1 C
  have hd : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨1/(B*(D*2*Real.sqrt 2)),by positivity,?_⟩
  filter_upwards [h,ha,hl,eventually_gt_atTop 1] with P hP hA hL ht
  have ht' := zero_lt_one.trans ht
  have h1 := hP P
  rw [abs_of_pos ht',show (P+P)/P = 2 by rw [← two_mul,mul_div_cancel_right₀ _ ht'.ne']] at h1
  have h2 : q P ≤ D*2*Real.sqrt 2*(P*planeA q P) := by
    apply (le_abs_self _).trans
    apply ((div_le_iff₀ (mul_pos ht' hA.1)).mp h1).trans
    have hC : C ≤ D := le_max_right _ _
    have := hA.1
    gcongr
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht'
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hb.le) (Real.log_pos ht).le
  linarith only [hL,h3]
end P21481
