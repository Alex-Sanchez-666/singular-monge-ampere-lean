import P21481.CapSector
import P21481.LevelTest
open scoped Pointwise
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}

theorem sector_slopes {D : Set E} {u : E → ℝ} {v A R ρ r : ℝ} {e : E}
    (h0 : (0:E) ∈ D) (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z)
    (hv : 0 < v) (hA : 0 < A) (hR : 0 < R) (hρ : 0 < ρ)
    (hr : 0 < r) (hrv : r*(2*A) < v)
    (hD : ∀ x : E, ‖x‖ ≤ 1 → r • x ∈ D)
    (hs : ∀ y ∈ sectionAt D u v, ‖y‖ ≤ A*R ∧ ⟪y,e⟫ ≤ A) :
    slopeImage D u (r • rankSector e ρ R⁻¹) ⊆ {y ∈ sectionAt D u v | -A ≤ ⟪y,e⟫} := by
  rintro y ⟨z,hz,hy⟩
  obtain ⟨x,⟨hx,hx1,hx2⟩,rfl⟩ := mem_smul_set.mp hz
  have hx0 := hρ.trans hx
  have H (p : E) (hp : p ∈ sectionAt D u v) :
      |⟪p,x⟫ - ‖x‖*⟪p,e⟫| ≤ A*‖x‖ := by
    rw [← real_inner_smul_right,← inner_sub_right]
    apply (abs_real_inner_le_norm _ _).trans
    apply (mul_le_mul (hs p hp).1 hx2.le (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp)
  have hmem := hD x hx1.le
  have hy' : y ∈ sectionAt D u v := by
    refine section_level_test hn hv hmem ?_ hy
    intro p hp
    rw [real_inner_smul_right]
    apply lt_of_le_of_lt _ hrv
    apply mul_le_mul_of_nonneg_left _ hr.le
    linarith [(abs_le.mp (H p hp)).2,mul_le_mul_of_nonneg_left (hs p hp).2 hx0.le,
      mul_le_mul_of_nonneg_left hx1.le hA.le]
  refine ⟨hy',?_⟩
  have ht := hy 0 h0
  rw [hu,zero_sub,inner_neg_right,real_inner_smul_right] at ht
  have hpos : 0 ≤ ⟪y,x⟫ := by
    apply le_of_mul_le_mul_left _ hr
    linarith [hn _ hmem]
  apply le_of_mul_le_mul_left _ hx0
  linarith [(abs_le.mp (H y hy')).2]
end P21481
