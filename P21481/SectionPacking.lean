import P21481.PatchLower
import P21481.PatchPacking

open Set MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The number of translated copies is bounded solely by the dimension
and the local comparison constants. -/
theorem section_packing_limit {D S : Set E} {w : E → ℝ} {e a v : E}
    {H c C : ℝ} {N : ℕ}
    (hc : Convex ℝ S) (hd : closure S ⊆ D) (he : e ∈ S) (ha : a ∈ S)
    (hk : IsCompact (closure S)) (hpos : 0 < μ.real S)
    (hconv : ConvexOn ℝ D w) (hcont : ContinuousOn w (closure S))
    (hH : 0 < H) (hdepth : w e = -H) (hb : ∀ z ∈ frontier S, 0 ≤ w z)
    (hw : ∀ x ∈ S, -2*H ≤ w x ∧ w x ≤ 0)
    (hv : ⟪v,a-e⟫ = H) (hstep : ∀ z ∈ S, -(N:ℝ)*⟪v,z-e⟫ ≤ H/4)
    (ht : μ (slopeImage D w S) ≠ ⊤)
    (hl : c * μ.real (innerCopy e a S) ≤ μ.real (slopeImage D w (innerCopy e a S)))
    (hu : μ.real (slopeImage D w S) ≤ C * μ.real S) :
    (N:ℝ) * ((1/32:ℝ) ^ Module.finrank ℝ E * c * (1/2:ℝ) ^ Module.finrank ℝ E) ≤ C := by
  have hs := polar_subset_slopes hconv hd hk hcont he hdepth hH hb
  have hsub : polarPatch S e a H ⊆ slopeImage D w S := by
    intro p hp
    exact hs (show ∀ z ∈ S, ⟪p,z-e⟫ ≤ H/2 from fun z hz => by linarith [hp.2 z hz])
  have hf := (measure_mono hsub |>.trans_lt (lt_top_iff_ne_top.mpr ht)).ne
  have hlo := patch_mass_lower μ hc (subset_closure.trans hd) he ha hw hf hl
  have hhi := patch_packing μ N hH hv hstep ht hs
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg N)).trans (hhi.trans hu)
end P21481
