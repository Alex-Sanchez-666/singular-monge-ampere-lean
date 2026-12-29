import P21481.RestrictedAxes
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}
variable [FiniteDimensional ℝ E] [NeZero d]

theorem cap_distortion {L T : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
    {t : ℝ} (ht : 0 < t) (hp : ∀ x y : E, ⟪L y,T x⟫ = t*⟪y,x⟫)
    {b : ℝ} (hb : 0 < b) (i : Fin d) (hi : b*p.l 0 ≤ p.l i)
    {e : E} (he : ‖e‖ = 1) (hl : ∀ j : Fin d, i < j → ⟪p.v j,e⟫ = 0)
    {x z : E} (hz : ‖T z‖ ≤ ‖T x‖) {c : ℝ} (hc : |c| ≤ 2*‖x‖)
    {s : ℝ} (hs : |s| = 1) :
    ‖T (s • (z + c • e))‖ ≤ (1+2/b)*‖T x‖ := by
  have ha := axis_norm_le (A:=L.toLinearMap) (v:=p.v) (w:=p.w) (l:=p.l)
    p.forward (p.pos 0).le (fun j => by rw [abs_of_pos (p.pos j)]; exact p.order (Fin.zero_le j)) x
  have htx : t*‖x‖ ≤ p.l 0 * ‖T x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
    rw [mul_assoc,← pow_two,← real_inner_self_eq_norm_sq,← hp]
    apply (real_inner_le_norm _ _).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have hte := long_rank_bound p ht hp i hl
  rw [he,mul_one] at hte
  have heq : 2*‖x‖*(t/p.l i) ≤ 2/b*‖T x‖ := by
    have hpi := p.pos i
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hi (norm_nonneg (T x)),
      mul_le_mul_of_nonneg_left htx hb.le]
  rw [map_smul,map_add,map_smul,norm_smul,Real.norm_eq_abs,hs,one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,add_mul,one_mul]
  exact add_le_add hz ((mul_le_mul hc hte (norm_nonneg _) (by positivity)).trans heq)
end P21481
