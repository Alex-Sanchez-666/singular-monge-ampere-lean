import P21481.RadialQuadraticApprox
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem annular_ellipsoid_model [FiniteDimensional ℝ E] {d : ℕ} (hd : 0 < d)
    {ω : ℝ} (hω : 0 < ω) :
    let W := modelRadial (E := E) d ω
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∃ ρ > (0:ℝ),
      ∀ x : E, ‖x‖ ∈ Icc (1/2:ℝ) 2 →
      ∃ (T : E ≃ₗ[ℝ] E) (m : ℝ) (g : E) (z : ℝ), 0 < m ∧
        (∀ v, a*‖v‖^2 ≤ m/2*‖T v‖^2 ∧ m/2*‖T v‖^2 ≤ b*‖v‖^2) ∧
        ∀ y ∈ ball x ρ, ‖y‖ ∈ Icc (1/2:ℝ) 2 →
          |removePlane W g z y - m/2*‖T (y-x)‖^2| ≤ (m/2*‖T (y-x)‖^2)/8 := by
  intro W
  let p := (d:ℝ)⁻¹
  let K := (1/ω)^p
  let a := p*(K*(2:ℝ)^(p-1))/2
  let b := K*(1/2:ℝ)^(p-1)/2
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d from hd))
  have hk : 0 < K := by unfold K; positivity
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨ρ,hρ,h⟩ := radial_quadratic_approx (E := E) hp hp' hk (show 0 < a/8 by positivity)
  refine ⟨a,ha,b,by unfold b; positivity,ρ,hρ,?_⟩
  intro x hx
  obtain ⟨T,hT,_,he⟩ := h x hx
  let m := K*‖x‖^(p-1)
  have hm : 0 < m := by
    have hx' : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx.1
    unfold m
    positivity
  obtain ⟨hl,_,hu⟩ := annular_power_bounds hk hp hp' hx
  have hf (v : E) : a*‖v‖^2 ≤ m/2*‖T v‖^2 ∧ m/2*‖T v‖^2 ≤ b*‖v‖^2 := by
    have hl' : 2*a ≤ p*m := hl
    have hu' : m ≤ 2*b := hu
    constructor
    · linarith [mul_le_mul_of_nonneg_right hl' (sq_nonneg ‖v‖),
        mul_le_mul_of_nonneg_left (hT v).1 hm.le]
    · linarith [mul_le_mul_of_nonneg_right hu' (sq_nonneg ‖v‖),
        mul_le_mul_of_nonneg_left (hT v).2 hm.le]
  refine ⟨T,m,m • x,W x - m*‖x‖^2,hm,hf,?_⟩
  intro y hy hy'
  apply le_trans (he y hy' (mem_ball.mp hy))
  rw [dist_eq_norm]
  linarith [(hf (y-x)).1]

end P21481
