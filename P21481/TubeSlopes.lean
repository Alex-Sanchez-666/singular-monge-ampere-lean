import P21481.DilatedTube
import P21481.LevelTest
import P21481.ScaledRadius
import P21481.TubeSupport
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {d : ℕ} [NeZero d] (q : SectionBlowup u d)


theorem eventual_rank_domain {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ T : E ≃ₗ[ℝ] E,
      (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      ∀ x : E, ‖x‖ ≤ 1 → T (r • x) ∈ closedBall (0:E) q.R := by
  have hR := q.radius
  filter_upwards [q.width (r/q.R) (div_pos hr hR)] with n hw
  intro T hp x hx
  let p := q.p n
  have ht := (q.heights n).1
  have h : ∀ i, |q.t n / p.l i| ≤ q.R/r := by
    intro i
    rw [abs_of_pos (div_pos ht (p.pos i)),div_le_div_iff₀ (p.pos i) hr]
    have hh := hw i
    rw [div_mul_eq_mul_div,div_le_iff₀ hR] at hh
    rw [mul_comm,mul_comm q.R]
    exact hh
  have he := axis_norm_le (A:=T.toLinearMap) (v:=p.v) (w:=p.w)
    (l:=fun i => q.t n / p.l i) (axis_rank p hp) (div_pos hR hr).le h (r • x)
  rw [mem_closedBall,dist_zero_right]
  apply he.trans
  rw [norm_smul,Real.norm_of_nonneg hr.le,← mul_assoc,div_mul_cancel₀ _ hr.ne']
  exact mul_le_of_le_one_right hR.le hx

theorem tube_slopes (hu : ContinuousOn u (closedBall (0:E) q.R))
    (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z) :
    ∃ M : ℝ, 0 < M ∧ ∀ v : ℝ, 1 ≤ v → ∀ r : ℝ, 0 < r →
      r*(M*v^(1/((d+1:ℕ):ℝ))) < v → ∀ᶠ n in atTop,
      ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      ∀ x : E, ‖x‖ ≤ 1 →
      (∀ i : Fin d, q.k ≤ i.val → |⟪(q.p n).v i,x⟫| ≤ v^(1/((d+1:ℕ):ℝ))/v) →
      slopes (closedBall (0:E) q.R) u (T (r • x)) ⊆
        sectionAt (closedBall (0:E) q.R) u (v*q.t n) := by
  obtain ⟨M,hM,H⟩ := dilated_tube_support q hu hn
  refine ⟨M,hM,?_⟩
  intro v hv r hr hs
  filter_upwards [H v hv,eventual_rank_domain q hr] with n he hd
  intro T hp x hx h
  have ht := (q.heights n).1
  apply section_level_test hn (mul_pos (zero_lt_one.trans_le hv) ht) (hd T hp x hx)
  intro z hz
  obtain ⟨y,rfl⟩ := (q.L n).surjective z
  rw [hp,real_inner_smul_right,real_inner_comm,mul_comm v]
  apply mul_lt_mul_of_pos_left _ ht
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (he x hx h y hz)) hr.le).trans_lt hs
end P21481
