import P21481.RadialIncrementSquare
import P21481.QuadraticModelError
import P21481.AxialSquareRoot
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_quadratic_approx [FiniteDimensional ℝ E] {p K η : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hk : 0 < K) (hη : 0 < η) :
    let f := fun r : ℝ => K*r^(1+p)/(1+p)
    let B := K*(1/2:ℝ)^(p-1)
    ∃ ρ > (0:ℝ), ∀ x : E, ‖x‖ ∈ Icc (1/2:ℝ) 2 →
      let m := K*‖x‖^(p-1)
      ∃ T : E ≃ₗ[ℝ] E, (∀ v, p*‖v‖^2 ≤ ‖T v‖^2 ∧ ‖T v‖^2 ≤ ‖v‖^2) ∧
        m ≤ B ∧ ∀ y : E, ‖y‖ ∈ Icc (1/2:ℝ) 2 → dist y x < ρ →
          |removePlane (fun z => f ‖z‖) (m • x) (f ‖x‖ - m*‖x‖^2) y -
            m/2*‖T (y-x)‖^2| ≤ η*dist y x^2 := by
  intro f B
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨ρ,hρ,hvar⟩ := annular_second_variation (p := p) (K := K) hη
  refine ⟨min ρ (η/2/B),lt_min hρ (by positivity),?_⟩
  intro x hx m
  have hx' : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx.1
  have hm : 0 < m := by unfold m; positivity
  have hb : m ≤ B := by
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2) hx.1 (sub_nonpos.mpr hp')) hk.le
  have hθ : ‖(‖x‖⁻¹ • x)‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx'.ne']
  obtain ⟨T,hT⟩ := axial_square_root hθ hp hp'
  refine ⟨T,fun v => (hT v).2,hb,?_⟩
  intro y hy hd
  have hy' : 0 < ‖y‖ := lt_of_lt_of_le (by norm_num) hy.1
  obtain ⟨hf,hg⟩ := radial_power_derivatives K hp
  obtain ⟨t,ht,he⟩ := second_order_remainder hx' hy' hf hg
  have ht' : t ∈ Icc (1/2:ℝ) 2 :=
    ⟨(le_min hx.1 hy.1).trans ht.1, ht.2.trans (max_le hx.2 hy.2)⟩
  have hn : |‖y‖-‖x‖| ≤ dist y x := by rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _
  have hdist : dist t ‖x‖ < ρ := by
    apply lt_of_le_of_lt _ (lt_min_iff.mp hd).1
    rw [Real.dist_eq]
    rcases le_total ‖x‖ ‖y‖ with h|h
    · rw [min_eq_left h,max_eq_right h] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hn
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    · rw [min_eq_right h,max_eq_left h] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hn
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [ht.1]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs] at hh
  have hs : B*dist y x ≤ η/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp (lt_min_iff.mp hd).2.le
  refine quadratic_model_error hp hp' hm hb dist_nonneg hs (hvar _ hx _ ht' hdist) hh
    (radial_increment_square hx.1 y) ?_ ?_
  · have hq : m*‖x‖ = K*‖x‖^p := by
      unfold m
      rw [mul_assoc,← Real.rpow_add_one hx'.ne',sub_add_cancel]
    change f ‖y‖ - f ‖x‖ - K*‖x‖^p*(‖y‖-‖x‖) =
      p*(K*t^(p-1))/2 * (‖y‖-‖x‖)^2 at he
    rw [radial_plane_split,hq,he,radial_distance_split]
    ring
  · rw [(hT (y-x)).1,dist_eq_norm]

end P21481
