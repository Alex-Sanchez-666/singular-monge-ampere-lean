import P21481.RayDomain
import P21481.RayJacobian
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

open Filter Topology

theorem rayDomain_open (e : E) (a : ℕ) : IsOpen (rayDomain e a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem ((innerSL ℝ e).continuous.continuousAt.eventually (lt_mem_nhds hz.1))
    ((rayF_deriv a hz.1).continuousAt.norm.eventually (gt_mem_nhds hz.2))

theorem rayDomain_estimate {a : ℕ} (ha : 0 < a) (he : ‖e‖ = 1) (hy : y ∈ rayDomain e a) :
    (‖y‖^2)^(a+2) < ⟪e,y⟫^(a+1) := by
  exact (rayDomain_lower ha he hy.1).trans_lt
    (mul_lt_of_lt_one_left (pow_pos hy.1 _) hy.2)

theorem rayDomain_bounded {a : ℕ} (ha : 0 < a) (he : ‖e‖ = 1) :
    Bornology.IsBounded (rayDomain e a) := by
  apply (isBounded_ball (x:=(0:E)) (r:=1)).subset
  intro z hz
  rw [mem_ball_zero_iff]
  have h := real_inner_le_norm e z
  rw [he,one_mul] at h
  have hl := (rayDomain_estimate ha he hz).trans_le (pow_le_pow_left₀ hz.1.le h _)
  rw [← pow_mul] at hl
  by_contra! hn
  exact hl.not_ge (pow_le_pow_right₀ hn (by omega))

theorem rayDomain_closure {a : ℕ} (ha : 0 < a) (he : ‖e‖ = 1)
    (hy : y ∈ closure (rayDomain e a)) :
    (y = 0 ∨ 0 < ⟪e,y⟫) ∧ ‖rayF e a y‖ ≤ 1 := by
  have hb : 0 ≤ ⟪e,y⟫ := closure_minimal
    (show rayDomain e a ⊆ {z | 0 ≤ ⟪e,z⟫} from fun _ h => h.1.le)
    (isClosed_le continuous_const (innerSL ℝ e).continuous) hy
  rcases hb.eq_or_lt with h|h
  · have hl : (‖y‖^2)^(a+2) ≤ ⟪e,y⟫^(a+1) := closure_minimal
      (show rayDomain e a ⊆ {z | (‖z‖^2)^(a+2) ≤ ⟪e,z⟫^(a+1)}
        from fun _ hz => (rayDomain_estimate ha he hz).le)
      (isClosed_le (by fun_prop) (by fun_prop)) hy
    rw [← h,zero_pow (by omega)] at hl
    have hy0 : y = 0 := by by_contra hn; exact hl.not_gt (by positivity)
    simp [hy0,rayF,rayD,rayMono]
  refine ⟨.inr h,?_⟩
  by_contra! hn
  have hf := mem_closure_iff_frequently.mp hy
  obtain ⟨z,hz,hz'⟩ := (hf.and_eventually
    ((rayF_deriv a h).continuousAt.norm.eventually (lt_mem_nhds hn))).exists
  exact hz.2.not_gt hz'
end P21481
