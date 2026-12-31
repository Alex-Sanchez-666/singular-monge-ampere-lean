import P21481.BallDifferentiable
import P21481.BallSupport
import P21481.LimitGradientLaw
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem round_height (B : ℝ → NonemptyCompacts E) (n : ℕ)
    {r : ℝ} (hr : 0 < r)
    (h : ∀ v > 0, (B v : Set E) = closedBall 0 (r * v ^ ((n:ℝ)+2)⁻¹)) :
    heightDomain B = univ ∧ limitHeight B =
      fun y => (((n:ℝ)+2) / r^(n+2)) * ballInverse n y := by
  have hβ : ((n:ℝ)+2)⁻¹ = (↑(n+2:ℕ) : ℝ)⁻¹ := by simp
  have he (v : ℝ) (hv : 0 < v) : (v ^ ((n:ℝ)+2)⁻¹)^(n+2) = v := by
    rw [hβ,Real.rpow_inv_natCast_pow hv.le (by omega)]
  have hlt (y : E) (v : ℝ) (hv : 0 < v) (h' : (‖y‖/r)^(n+2) < v) :
      y ∈ interior (B v : Set E) := by
    rw [h v hv]
    apply ball_subset_interior_closedBall
    rw [mem_ball_zero_iff,mul_comm,← div_lt_iff₀ hr]
    exact lt_of_not_ge fun hn => h'.not_ge ((he v hv).symm.le.trans
      (pow_le_pow_left₀ (by positivity) hn _))
  constructor
  · apply eq_univ_of_forall
    intro y
    exact ⟨(‖y‖/r)^(n+2)+1,by positivity, hlt y ((‖y‖/r)^(n+2)+1) (by positivity) (by linarith)⟩
  funext y
  have hh : limitHeight B y = (‖y‖/r)^(n+2) := by
    have hp : 0 ≤ (‖y‖/r)^(n+2) := by positivity
    unfold limitHeight
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ?_
    · exact csInf_le ⟨0,fun _ hv => hv.1.le⟩
        ⟨by positivity,interior_subset (hlt y _ (by positivity) (by linarith))⟩
    refine le_csInf ⟨_,add_pos_of_nonneg_of_pos hp one_pos,
      interior_subset (hlt y _ (by positivity) (by linarith))⟩ ?_
    rintro v ⟨hv,hv'⟩
    rw [h v hv,mem_closedBall_zero_iff,mul_comm,← div_le_iff₀ hr] at hv'
    exact (pow_le_pow_left₀ (by positivity) hv' _).trans (he v hv).le
  rw [hh,ballInverse,div_pow]
  field_simp

end P21481
