import P21481.RadialPowerDerivatives
import P21481.SecondOrderRemainder
import P21481.RadialPlaneSplit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_annulus_quadratic {d : ℕ} (hd : 0 < d) {ω : ℝ} (hω : 0 < ω) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ x : E, ‖x‖ ∈ Icc (1/2:ℝ) 2 →
      ∃ (m : E) (z : ℝ), ∀ y : E, ‖y‖ ∈ Icc (1/2:ℝ) 2 →
        a * dist y x ^ 2 ≤ removePlane (modelRadial d ω) m z y ∧
        removePlane (modelRadial d ω) m z y ≤ b * dist y x ^ 2 := by
  let p := (d:ℝ)⁻¹
  let K := (1/ω)^p
  let f := fun s : ℝ => K*s^(1+p)/(1+p)
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d from hd))
  have hk : 0 < K := by unfold K; positivity
  let a := p*(K*(2:ℝ)^(p-1))/2
  let b := K*(1/2:ℝ)^(p-1)/2
  refine ⟨a,by unfold a; positivity,b,by unfold b; positivity,?_⟩
  intro x hx
  let q := K*‖x‖^(p-1)
  have hx' : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx.1
  obtain ⟨hl,hm,hu⟩ := annular_power_bounds hk hp hp' hx
  refine ⟨q • x,f ‖x‖ - q*‖x‖^2,?_⟩
  intro y hy
  apply radial_plane_bounds f x y (hl.trans hm) hu
  have hy' : 0 < ‖y‖ := lt_of_lt_of_le (by norm_num) hy.1
  obtain ⟨hf,hg⟩ := radial_power_derivatives K hp
  obtain ⟨t,ht,he⟩ := second_order_remainder hx' hy' hf hg
  have ht' : t ∈ Icc (1/2:ℝ) 2 :=
    ⟨(le_min hx.1 hy.1).trans ht.1, ht.2.trans (max_le hx.2 hy.2)⟩
  obtain ⟨hl',hm',hu'⟩ := annular_power_bounds hk hp hp' ht'
  have hq : K*‖x‖^(p-1)*‖x‖ = K*‖x‖^p := by
    rw [mul_assoc,← Real.rpow_add_one hx'.ne',sub_add_cancel]
  change f ‖y‖ - f ‖x‖ - K*‖x‖^p*(‖y‖-‖x‖) =
    p*(K*t^(p-1))/2 * (‖y‖-‖x‖)^2 at he
  rw [hq,he]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [hl']) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (by linarith only [hm'.trans hu']) (sq_nonneg _)⟩

end P21481
