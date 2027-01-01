import P21481.MedianCompactImage
import Mathlib.MeasureTheory.Measure.Regular
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K A : Set E} {u : E → ℝ}

theorem slope_mass_from_compacts [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsLocallyFiniteMeasure ν] (hm : ∀ K : Set E, IsCompact K →
      ν K = μ (slopeImage univ u K)) (ha : MeasurableSet A) :
    ν A = μ (slopeImage univ u A) := by
  have mono {B C : Set E} (h : B ⊆ C) : slopeImage univ u B ⊆ slopeImage univ u C := by
    rintro y ⟨x,hx,hy⟩
    exact ⟨x,h hx,hy⟩
  apply le_antisymm
  · by_contra! h
    obtain ⟨K,hs,hk,hl⟩ := ha.exists_lt_isCompact h
    rw [hm K hk] at hl
    exact hl.not_ge (measure_mono (mono hs))
  by_contra! h
  obtain ⟨O,hs,ho,hl⟩ := A.exists_isOpen_lt_of_lt _ h
  let : LocallyCompactSpace O := ho.locallyCompactSpace
  let K := fun n : ℕ => (Subtype.val : O → E) '' compactCovering O n
  have hk (n : ℕ) : IsCompact (K n) := (isCompact_compactCovering O n).image continuous_subtype_val
  have hsub (n : ℕ) : K n ⊆ O := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hinc : Monotone (fun n => slopeImage univ u (K n)) :=
    fun _ _ he => mono (image_mono (compactCovering_subset O he))
  have hcov : slopeImage univ u A ⊆ ⋃ n, slopeImage univ u (K n) := by
    rintro y ⟨x,hx,hy⟩
    obtain ⟨n,hn⟩ := exists_mem_compactCovering (⟨x,hs hx⟩ : O)
    exact mem_iUnion.mpr ⟨n,x,⟨⟨x,hs hx⟩,hn,rfl⟩,hy⟩
  apply hl.not_ge
  apply (measure_mono hcov).trans
  rw [hinc.measure_iUnion]
  apply iSup_le
  intro n
  rw [← hm _ (hk n)]
  exact measure_mono (hsub n)
end P21481
