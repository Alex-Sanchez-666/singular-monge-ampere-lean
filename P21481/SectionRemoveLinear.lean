import P21481.SectionScaledLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


omit [FiniteDimensional ℝ E] in
theorem section_remove_linear {F : E → ℝ} {P : E →L[ℝ] E} {g v : E} {η α : ℝ}
    (hη : 0 < η) (hα : 0 < α) (ha : α ≤ 1) (hk : α*‖P‖ ≤ η)
    (he : ∀ z : E, ‖z‖ ≤ ‖v‖ → 0 ≤ F z ∧
      |F z - ⟪g,z⟫ - ⟪P z,z⟫/2| ≤ η*‖z‖^2 + η*α*‖v‖^2) :
    |F v - ⟪P v,v⟫/2| ≤ 5*η*‖v‖^2 := by
  have hl (z : E) (hz : ‖z‖ = ‖v‖) : -3*η*‖v‖^2 ≤ ⟪g,z⟫ := by
    have hn : ‖α • z‖ = α*‖v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hα,hz]
    have hs := he (α • z) (hn.le.trans (mul_le_of_le_one_left (norm_nonneg _) ha))
    have hm := (abs_le.mp hs.2).2
    rw [hn,real_inner_smul_right,map_smul,real_inner_smul_left,real_inner_smul_right] at hm
    have hb := (le_abs_self _).trans (section_form_bound P z)
    rw [hz] at hb
    have h1 := mul_le_mul_of_nonneg_left hb (sq_nonneg α)
    have h2 := mul_le_mul_of_nonneg_right hk (show 0 ≤ α*‖v‖^2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left ha (show 0 ≤ η*α*‖v‖^2 by positivity)
    apply (mul_le_mul_iff_right₀ hα).mp
    linarith only [hs.1,hm,h1,h2,h3,show 0 ≤ η*α*‖v‖^2 by positivity]
  have hm := hl (-v) (norm_neg v)
  rw [inner_neg_right] at hm
  have h := abs_le.mp (he v le_rfl).2
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ η*‖v‖^2 by positivity)
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,hm,hl v rfl,h1]
end P21481
