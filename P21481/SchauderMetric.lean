import P21481.SchauderMatrixBound
import P21481.SchauderMatrixTrace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {L M : (E →L[ℝ] E) →L[ℝ] ℝ} {B C : E →L[ℝ] E} {a K : ℝ}

theorem schMetric_change (ha : 0 < a)
    (hb : ∀ v, B (schMatrix L v) = v) (hc : ∀ v, schMatrix M (C v) = v)
    (hn : ∀ v, ‖B v‖ ≤ ‖v‖ / a) (hm : ∀ v, ‖C v‖ ≤ ‖v‖ / a) (v : E) :
    ‖B v - C v‖ ≤ ‖M-L‖ * ‖v‖ / a ^ 2 := by
  have he : B v - C v = B (schMatrix (M-L) (C v)) := by
    rw [schMatrix_sub,hc,map_sub,hb]
  rw [he]
  refine (hn _).trans ?_
  calc
    _ ≤ ‖M-L‖ * (‖v‖ / a) / a := by
      apply div_le_div_of_nonneg_right _ ha.le
      exact (schMatrix_bound _ _).trans (mul_le_mul_of_nonneg_left (hm v) (norm_nonneg (M-L)))
    _ = _ := by ring

theorem schMetric_bounds (ha : 0 < a) (hk : 0 < K) (hL : ‖L‖ ≤ K)
    (hl : ∀ v, a * ‖v‖ ^ 2 ≤ L (schRank v v))
    (hb : ∀ v, schMatrix L (B v) = v) (hn : ∀ v, ‖B v‖ ≤ ‖v‖ / a) (v : E) :
    ‖v‖ ^ 2 ≤ K ^ 2 / a * ⟪B v,v⟫ ∧ ⟪B v,v⟫ ≤ ‖v‖ ^ 2 / a := by
  have hd := schMatrix_diag L (B v)
  rw [hb,real_inner_comm] at hd
  constructor
  · have h := (schMatrix_bound L (B v)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    rw [hb] at h
    calc
      _ ≤ (K * ‖B v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h _
      _ = K ^ 2 / a * (a * ‖B v‖ ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hl _).trans_eq hd.symm) (by positivity)
  · exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hn v) (norm_nonneg _)).trans_eq (by ring))

/-- Frozen metric data for radial kernels, with the original ellipticity tests. -/
theorem schMetric_exists (ha : 0 < a) (hk : 0 < K) (hL : ‖L‖ ≤ K)
    (hl : ∀ v, a * ‖v‖ ^ 2 ≤ L ((innerSL ℝ v).smulRight v)) :
    ∃ B : E →L[ℝ] E, (∀ v, schMatrix L (B v) = v) ∧
      (∀ v, B (schMatrix L v) = v) ∧ (∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫) ∧
      (∀ v, ‖B v‖ ≤ ‖v‖ / a) ∧ L B = (Module.finrank ℝ E : ℝ) ∧
      ∀ v, L (schRank (B v) (B v)) = ⟪B v,v⟫ ∧
        ‖v‖ ^ 2 ≤ K ^ 2 / a * ⟪B v,v⟫ ∧ ⟪B v,v⟫ ≤ ‖v‖ ^ 2 / a := by
  obtain ⟨B,hr,hlft,hs,hn⟩ := schMatrix_inverse L ha hl
  refine ⟨B,hr,hlft,hs,hn,schMatrix_trace L B hs hr,fun v =>
    ⟨?_,schMetric_bounds ha hk hL hl hr hn v⟩⟩
  rw [← schMatrix_diag,hr,real_inner_comm]

end P21481
