import P21481.Restriction
open Set
namespace P21481
variable {E : Type*} [TopologicalSpace E]
  {K : Set E} {v ℓ : E → ℝ}

/-- Simultaneous choice of a positive tilt intercept and an upper bound
on the tilt parameter, valid on a compact set away from the exposed point. -/
theorem tilt_positive_on_compact (hK : IsCompact K)
    (hv : ContinuousOn v K) (hℓ : ContinuousOn ℓ K)
    (hn : ∀ z ∈ K, 0 ≤ v z) (hzero : ∀ z ∈ K, v z = 0 → ℓ z < 0) :
    ∃ δ > 0, ∀ ε ∈ Ioc 0 δ, ∀ z ∈ K, 0 < v z - ε * (ℓ z + δ) := by
  by_cases hne : K.Nonempty
  · let g := fun z => max (v z) (-ℓ z)
    have hg : ContinuousOn g K := hv.sup hℓ.neg
    obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hne hg
    have hp : 0 < g x := by
      rcases (hn x hx).eq_or_lt with h|h
      · exact (neg_pos.mpr (hzero x hx h.symm)).trans_le (le_max_right _ _)
      · exact h.trans_le (le_max_left _ _)
    obtain ⟨M,hM⟩ := hK.bddAbove_image hℓ
    let B := max M 0 + 1
    have hB : 0 < B := by unfold B; linarith [le_max_right M (0:ℝ)]
    let δ := min 1 (min (g x/2) (g x/(2*B)))
    have hδ : 0 < δ := lt_min one_pos (lt_min (half_pos hp) (div_pos hp (by positivity)))
    have hd1 : δ ≤ 1 := min_le_left _ _
    have hd2 : δ ≤ g x/2 := (min_le_right (1:ℝ) _).trans (min_le_left _ _)
    have hd3 : δ ≤ g x/(2*B) := (min_le_right (1:ℝ) _).trans (min_le_right _ _)
    refine ⟨δ,hδ,?_⟩
    intro ε hε z hz
    have hzB : ℓ z + δ ≤ B :=
      add_le_add ((hM (mem_image_of_mem ℓ hz)).trans (le_max_left _ _)) hd1
    have hεB : ε * (2*B) ≤ g x :=
      (le_div_iff₀ (by positivity : 0 < 2*B)).mp (hε.2.trans hd3)
    have hh : g x ≤ max (v z) (-ℓ z) := hmin hz
    rcases le_max_iff.mp hh with hl|hl
    · linarith [mul_le_mul_of_nonneg_left hzB hε.1.le]
    · exact sub_pos.mpr ((mul_neg_of_pos_of_neg hε.1
        (by linarith : ℓ z + δ < 0)).trans_le (hn z hz))
  · exact ⟨1,one_pos,fun _ _ z hz => (hne ⟨z,hz⟩).elim⟩

theorem tilted_sublevel_exposing_bound [T2Space E] (hK : IsCompact K)
    (hv : ContinuousOn v K) (hℓ : ContinuousOn ℓ K)
    (hn : ∀ z ∈ K, 0 ≤ v z) (hzero : ∀ z ∈ K, v z = 0 → ℓ z ≤ 0)
    {η : ℝ} (hη : 0 < η) (δ : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ z ∈ K,
      v z - ε * (ℓ z + δ) < 0 → ℓ z < η := by
  let A := K ∩ ℓ ⁻¹' Ici η
  have hA : IsCompact A := hK.of_isClosed_subset
    (hℓ.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici) inter_subset_left
  have hno : ∀ z ∈ A, v z = 0 → ℓ z + δ < 0 := by
    intro z hz he
    exact (hη.not_ge (le_trans hz.2 (hzero z hz.1 he))).elim
  obtain ⟨b,hb,h⟩ := tilt_positive_on_compact hA (hv.mono inter_subset_left)
    ((hℓ.mono inter_subset_left).add continuousOn_const) (fun z hz => hn z hz.1) hno
  refine ⟨b,hb,?_⟩
  intro ε hε z hz hw
  by_contra! hh
  have hl : 0 < v z - ε * (ℓ z + δ + b) := h ε hε z ⟨hz,hh⟩
  linarith [mul_pos hε.1 hb]
end P21481
