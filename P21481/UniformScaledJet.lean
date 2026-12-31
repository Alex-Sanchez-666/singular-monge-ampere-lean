import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def scaledJet (V : E → ℝ) (x p : E) (t : ℝ) (u : E) : ℝ :=
  (V (x + t • u) - V x - ⟪p,t • u⟫) / t^2

theorem SecondExpansion.uniform_jet {V : E → ℝ} {x p : E} {C : E →L[ℝ] E}
    (h : SecondExpansion V x p C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u ∈ closedBall (0:E) 1,
      |scaledJet V x p t u - ⟪C u,u⟫ / 2| ≤ ε := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (h.2 ε he)
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  intro u hu
  rw [mem_closedBall,dist_zero_right] at hu
  have hp := ht.1
  have hn : ‖t • u‖ ≤ t := by
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    exact mul_le_of_le_one_right hp.le hu
  have hs := hb (show t • u ∈ ball (0:E) r by
    rw [mem_ball,dist_zero_right]; exact hn.trans_lt ht.2)
  change |V (x + t • u) - V x - ⟪p,t • u⟫ - ⟪C (t • u),t • u⟫ / 2| ≤ ε * ‖t • u‖^2 at hs
  rw [map_smul,real_inner_smul_left,real_inner_smul_right (C u) u] at hs
  have hq : scaledJet V x p t u - ⟪C u,u⟫ / 2 =
      (V (x + t • u) - V x - ⟪p,t • u⟫ - t * (t * ⟪C u,u⟫) / 2) / t^2 := by
    unfold scaledJet
    field_simp
  rw [hq,abs_div,abs_of_pos (pow_pos hp 2),div_le_iff₀ (pow_pos hp 2)]
  exact hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) he.le)

end P21481
