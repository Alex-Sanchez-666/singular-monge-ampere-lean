import P21481.AngularNorm
import P21481.RankSublevel
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

theorem angularRank_lower (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hb : 0 < ⟪e,y⟫)
    (hl : a ≤ l) :
    angularWeight e l a y * angularEuler a f D (sectionAngle V e y) ≤
      ‖angularRank e l a f D y‖ := by
  have hn : 0 ≤ (l:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hl)
  have hs : (angularWeight e l a y * angularEuler a f D (sectionAngle V e y))^2 ≤
      ‖angularRank e l a f D y‖^2 := by
    rw [angularRank_sq l a f D he ho hb,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  exact le_of_sq_le_sq hs (norm_nonneg _)

theorem angularSublevel_power (he : ‖e‖ = 1) (ho : e ∈ Vᗮ)
    (hl : a ≤ l) (hy : y ∈ rankSublevel (sectionCone e W) (angularRank e l a f D)) :
    (‖y‖^2)^l * angularEuler a f D (sectionAngle V e y) < ⟪e,y⟫^(a+1) := by
  have hb := hy.1.1
  have h := (angularRank_lower he ho hb hl).trans_lt hy.2
  rw [angularWeight,rayMono,inv_pow] at h
  rw [pow_succ ⟪e,y⟫ a]
  field_simp at h
  exact h
end P21481
