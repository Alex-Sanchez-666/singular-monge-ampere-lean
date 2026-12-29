import P21481.Comparison
open Set
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (T L : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
  (hpair : ∀ x y : E, ⟪L y, T x⟫ = t * ⟪y, x⟫)

include ht hpair
theorem slopes_coord_change {D : Set E} {u : E → ℝ} {x y : E} :
    y ∈ slopes (T ⁻¹' D) (fun z => u (T z) / t) x ↔
      L y ∈ slopes D u (T x) := by
  constructor
  · intro h z hz
    obtain ⟨w, rfl⟩ := T.surjective z
    have hs : u (T x) / t + ⟪y, w - x⟫ ≤ u (T w) / t := h w hz
    have hs' := (le_div_iff₀ ht).mp hs
    rw [add_mul, div_mul_cancel₀ _ ht.ne'] at hs'
    rw [← map_sub T w x, hpair]
    linarith
  · intro h z hz
    have hs := h (T z) hz
    rw [← map_sub T z x, hpair] at hs
    apply (le_div_iff₀ ht).mpr
    rw [add_mul, div_mul_cancel₀ _ ht.ne']
    linarith

theorem sectionAt_coord_change (D : Set E) (u : E → ℝ) (v : ℝ) :
    sectionAt (T ⁻¹' D) (fun z => u (T z) / t) v =
      L ⁻¹' sectionAt D u (t * v) := by
  ext y
  constructor
  · intro h z hz
    obtain ⟨w, rfl⟩ := T.surjective z
    have hs : ⟪y, w⟫ - u (T w) / t ≤ v := h w hz
    have hs' := mul_le_mul_of_nonneg_right hs ht.le
    rw [sub_mul, div_mul_cancel₀ _ ht.ne'] at hs'
    rw [hpair]
    linarith
  · intro h z hz
    have hs := h (T z) hz
    rw [hpair] at hs
    apply (mul_le_mul_iff_left₀ ht).mp
    rw [sub_mul, div_mul_cancel₀ _ ht.ne']
    linarith

theorem slopeImage_coord_change (D A : Set E) (u : E → ℝ) :
    L '' slopeImage (T ⁻¹' D) (fun z => u (T z) / t) A =
      slopeImage D u (T '' A) := by
  ext p
  constructor
  · rintro ⟨y, ⟨x, hx, hy⟩, rfl⟩
    exact ⟨T x, ⟨x, hx, rfl⟩, (slopes_coord_change T L ht hpair).mp hy⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hp⟩
    refine ⟨L.symm p, ⟨x, hx, ?_⟩, L.apply_symm_apply p⟩
    apply (slopes_coord_change T L ht hpair).mpr
    simpa only [L.apply_symm_apply] using hp
end P21481
