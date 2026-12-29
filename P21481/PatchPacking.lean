import P21481.InnerCopy

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Set E} {e a v : E} {H : ℝ}

/-- The step in the exposing direction separates the copies by more
than the entire width of the strip. -/
theorem patch_separated (hH : 0 < H) (hv : ⟪v,a-e⟫ = H) {i j : ℕ} (hij : i < j)
    {x : E} (hi : x + (i:ℝ) • v ∈ polarPatch S e a H)
    (hj : x + (j:ℝ) • v ∈ polarPatch S e a H) : False := by
  have hl := (abs_le.mp hi.1).1
  have hr := (abs_le.mp hj.1).2
  rw [inner_add_left,real_inner_smul_left,hv] at hl hr
  have h : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  linarith [mul_le_mul_of_nonneg_right h hH.le]

variable [MeasurableSpace E] [BorelSpace E]

theorem patch_packing (μ : Measure E) [μ.IsAddHaarMeasure]
    (N : ℕ) (hH : 0 < H) (hv : ⟪v,a-e⟫ = H)
    (hstep : ∀ z ∈ S, -(N:ℝ)*⟪v,z-e⟫ ≤ H/4)
    {T : Set E} (ht : μ T ≠ ⊤)
    (hsub : {p | ∀ z ∈ S, ⟪p,z-e⟫ ≤ H/2} ⊆ T) :
    (N:ℝ) * μ.real (polarPatch S e a H) ≤ μ.real T := by
  let f (i : ℕ) := (fun x : E => x + (i:ℝ) • v) ⁻¹' polarPatch S e a H
  have hd : (Finset.range N : Set ℕ).PairwiseDisjoint f := by
    rw [pairwiseDisjoint_iff]
    rintro i _ j _ ⟨x,hi,hj⟩
    rcases lt_trichotomy i j with h|h|h
    · exact (patch_separated hH hv h hi hj).elim
    · exact h
    exact (patch_separated hH hv h hj hi).elim
  have hs (i : ℕ) (hi : i ∈ Finset.range N) : f i ⊆ T := by
    intro x hx
    apply hsub
    intro z hz
    have hm : x + (i:ℝ) • v ∈ polarPatch S e a H := hx
    have hh := hm.2 z hz
    rw [inner_add_left,real_inner_smul_left] at hh
    have hiN : (i:ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
    rcases le_total 0 ⟪v,z-e⟫ with h|h
    · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) h]
    · linarith [hstep z hz,mul_le_mul_of_nonpos_right hiN h]
  have hvol := measureReal_mono (μ:=μ) (iUnion₂_subset hs) ht
  rw [measureReal_biUnion_finset hd
    (fun i _ => (polarPatch_closed S e a H).measurableSet.preimage (measurable_id.add_const _))
    (fun i hi => (measure_mono (hs i hi) |>.trans_lt (lt_top_iff_ne_top.mpr ht)).ne)] at hvol
  have hval (i : ℕ) : μ.real (f i) = μ.real (polarPatch S e a H) := by
    simp only [f,measureReal_def,measure_preimage_add_right]
  simpa only [hval,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hvol
end P21481
