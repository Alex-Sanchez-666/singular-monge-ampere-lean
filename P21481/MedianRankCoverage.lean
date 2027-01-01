import P21481.LimitSlopePair
import P21481.Restriction
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K A : Set E} {u : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem compact_rank_coverage {ι : Type*} (F : Ultrafilter ι)
    {D : ι → Set E} {v : ι → E → ℝ}
    (ht : ∀ z, Tendsto (fun i => v i z) (F : Filter ι) (𝓝 (u z)))
    (hk : IsCompact K) (hne : K.Nonempty) {L : Set E} (hl : IsCompact L)
    (hu : ∀ y ∈ L, ∀ x ∈ K, y ∈ slopes K u x → x ∈ interior K)
    {M : ℝ} (hb : ∀ᶠ i in (F : Filter ι), ConvexOn ℝ (D i) (v i) ∧
      ContinuousOn (v i) K ∧ K ⊆ D i ∧ ∀ x ∈ K, ∃ q ∈ slopes (D i) (v i) x, ‖q‖ ≤ M) :
    ∀ᶠ i in (F : Filter ι), L ⊆ slopeImage (D i) (v i) K := by
  by_contra h
  have bad := (not_eventually.mp h).eventually.and hb
  have ex : ∀ᶠ i in (F : Filter ι), ∃ y ∈ L, ∃ x ∈ K, y ∈ slopes K (v i) x ∧ x ∉ interior K := by
    filter_upwards [bad] with i hi
    obtain ⟨y,hy,hn⟩ := Set.not_subset.mp hi.1
    have hc : ContinuousOn (fun x => v i x - ⟪y,x⟫) K :=
      hi.2.2.1.sub (continuousOn_const.inner continuousOn_id)
    obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn hne hc
    have hp : y ∈ slopes K (v i) x := by
      intro z hz
      have hh : v i x - ⟪y,x⟫ ≤ v i z - ⟪y,z⟫ := hm hz
      rw [inner_sub_right]
      linarith
    refine ⟨y,hy,x,hx,hp,fun he => hn ⟨x,hx,?_⟩⟩
    rwa [← slopes_restrict hi.2.1 hi.2.2.2.1 he]
  choose! Y X H using fun i (hi : ∃ y ∈ L, ∃ x ∈ K, y ∈ slopes K (v i) x ∧ x ∉ interior K) =>
    show ∃ y x, y ∈ L ∧ x ∈ K ∧ y ∈ slopes K (v i) x ∧ x ∉ interior K from by
      obtain ⟨y,hy,x,hx,hp,hout⟩ := hi
      exact ⟨y,x,hy,hx,hp,hout⟩
  have he := ex.mono fun i hi => H i hi
  obtain ⟨y,hy,hyt⟩ := compact_ultralimit F hl (he.mono fun _ h => h.1)
  obtain ⟨x,hx,hxt⟩ := compact_ultralimit F hk (he.mono fun _ h => h.2.1)
  have hp : y ∈ slopes K u x := by
    intro z hz
    have h0 : Tendsto (fun i => M * ‖x-X i‖) (F : Filter ι) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x:=x)).sub hxt).norm.const_mul M
    have h1 := ((ht x).sub h0).add (hyt.inner (tendsto_const_nhds.sub hxt : Tendsto
      (fun i => z-X i) (F : Filter ι) (𝓝 (z-x))))
    rw [sub_zero] at h1
    apply le_of_tendsto_of_tendsto h1 (ht z)
    filter_upwards [hb,he] with i hi hi'
    obtain ⟨q,hq,hb'⟩ := hi.2.2.2 x hx
    have h2 := hq (X i) (hi.2.2.1 hi'.2.1)
    have h3 := (real_inner_le_norm q (x-X i)).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))
    rw [inner_sub_right] at h2 h3
    linarith [hi'.2.2.1 z hz]
  obtain ⟨i,hi,hi'⟩ := (he.and (hxt.eventually (isOpen_interior.mem_nhds (hu y hy x hx hp)))).exists
  exact hi.2.2.2 hi'
end P21481
