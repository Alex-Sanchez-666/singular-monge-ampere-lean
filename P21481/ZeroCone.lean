import P21481.Sections
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K D : Set E} {u : E → ℝ}

/-- Uniform zero-cone estimate in sublevel form. On any compact set
of polar directions the conjugate height at t y is at most ε t for
all sufficiently small positive t. -/
theorem zero_cone_uniform (hD : IsCompact D) (hK : IsCompact K)
    (hc : ContinuousOn u D) (hn : ∀ z ∈ D, 0 ≤ u z)
    (hpolar : ∀ y ∈ K, ∀ z ∈ D, u z = 0 → ⟪y,z⟫ ≤ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Ioc 0 δ, ∀ y ∈ K, t • y ∈ sectionAt D u (ε*t) := by
  let S := (K ×ˢ D) ∩ {p : E × E | ε ≤ ⟪p.1,p.2⟫}
  have hs : IsCompact S := (hK.prod hD).inter_right
    (isClosed_le continuous_const (continuous_fst.inner continuous_snd))
  by_cases hne : S.Nonempty
  · have hu : ContinuousOn (fun p : E × E => u p.2) S :=
      hc.comp continuous_snd.continuousOn (fun _ hp => hp.1.2)
    obtain ⟨q,hq,hmin⟩ := hs.exists_isMinOn hne hu
    have hpos : 0 < u q.2 := by
      refine (hn _ hq.1.2).lt_of_ne ?_
      intro h
      exact he.not_ge (le_trans hq.2 (hpolar _ hq.1.1 _ hq.1.2 h.symm))
    obtain ⟨M,hM⟩ := hs.bddAbove_image
      ((continuous_fst.inner continuous_snd).continuousOn :
        ContinuousOn (fun p : E × E => ⟪p.1,p.2⟫) S)
    have hm : 0 < M := he.trans_le (le_trans hq.2 (hM (mem_image_of_mem _ hq)))
    refine ⟨u q.2 / M, div_pos hpos hm, ?_⟩
    intro t ht y hy z hz
    rw [real_inner_smul_left]
    by_cases h : ε ≤ ⟪y,z⟫
    · have hp : (y,z) ∈ S := ⟨⟨hy,hz⟩,h⟩
      have h1 : ⟪y,z⟫ ≤ M := hM (mem_image_of_mem _ hp)
      have h2 : u q.2 ≤ u z := hmin hp
      have h3 := (mul_le_mul_of_nonneg_left h1 ht.1.le).trans
        (((le_div_iff₀ hm).mp ht.2).trans h2)
      exact (sub_nonpos.mpr h3).trans (mul_nonneg he.le ht.1.le)
    · nlinarith [hn z hz, mul_le_mul_of_nonneg_left (le_of_not_ge h) ht.1.le]
  · refine ⟨1,one_pos,?_⟩
    intro t ht y hy z hz
    have h : ⟪y,z⟫ ≤ ε := le_of_not_ge fun h => hne ⟨(y,z),⟨hy,hz⟩,h⟩
    rw [real_inner_smul_left]
    nlinarith [hn z hz, mul_le_mul_of_nonneg_left h ht.1.le]
end P21481
