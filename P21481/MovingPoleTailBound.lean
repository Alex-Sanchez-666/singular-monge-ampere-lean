import P21481.MovingPoleError
import P21481.MovingPoleLimit
import P21481.ShortTail
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

theorem moving_pole_tail_bound (D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    {v : E} (hv : ‖Q v‖ = 1) (hq : ∀ x, ⟪Q v,Q x⟫ • Q v = Q x)
    (w : ℕ → OrthonormalBasis (Fin d) ℝ E) (hw : ∀ n, w n 0 = ‖D n v‖⁻¹ • D n v)
    {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∀ᶠ n in atTop, ∀ x ∈ shortTail (w n) 1 b,
      ‖(D n).symm (w n 0)‖ ≤ b^N * ‖(D n).symm x‖ := by
  let F := fun n => (D n).toContinuousLinearEquiv.toContinuousLinearMap
  let u := fun n => w n 0
  let c := fun n => ‖F n - Q‖ + ‖Q‖ * ‖Q v-u n‖
  obtain ⟨_,hu,ht⟩ := moving_pole_limit D Q hD hv
  have hu' : Tendsto u atTop (𝓝 (Q v)) := by unfold u; simp_rw [hw]; exact hu
  have hc : Tendsto c atTop (𝓝 0) := by
    have h := (hD.sub (tendsto_const_nhds (x:=Q))).norm.add
      (((tendsto_const_nhds (x:=Q v)).sub hu').norm.const_mul ‖Q‖)
    simpa only [sub_self,norm_zero,mul_zero,add_zero] using h
  have ht' : Tendsto (fun n => ‖(D n).symm (u n)‖ * c n) atTop (𝓝 0) := by
    unfold u
    simp_rw [hw]
    simpa only [mul_zero] using ht.mul hc
  filter_upwards [ht'.eventually (gt_mem_nhds (mul_pos (pow_pos hb N) hb))] with n hn
  rintro x ⟨_,i,hi,hx⟩
  have ho : ⟪w n i,u n⟫ = 0 := by
    have hne : i ≠ 0 := by intro h; subst i; simp at hi
    simp [u,orthonormal_iff_ite.mp (w n).orthonormal,hne]
  have hh : |⟪w n i,x⟫| ≤ c n * ‖(D n).symm x‖ := by
    have h := moving_pole_error Q (F n) hq hv ((w n).norm_eq_one i) ho ((D n).symm x)
    change |⟪w n i,D n ((D n).symm x)⟫| ≤ _ at h
    rwa [LinearEquiv.apply_symm_apply] at h
  apply le_of_mul_le_mul_right _ hb
  calc
    _ ≤ ‖(D n).symm (u n)‖ * (c n * ‖(D n).symm x‖) :=
      mul_le_mul_of_nonneg_left (hx.le.trans hh) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc,mul_right_comm (b^N)]
      exact mul_le_mul_of_nonneg_right (le_of_lt hn) (norm_nonneg _)
end P21481
