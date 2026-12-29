import P21481.RadialCompression
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*}
  [MeasurableSpace E]

theorem band_packing (μ : Measure E) {N : ℕ} (F : Fin N → Set E) {B : Set E}
    {m : ℝ≥0∞} (hm : ∀ i, m ≤ μ (F i)) (ho : ∀ i, MeasurableSet (F i))
    (hb : ∀ i, F i ⊆ B) (hs : ∀ i j : Fin N, i < j → Disjoint (F i) (F j)) :
    (N : ℝ≥0∞) * m ≤ μ B := by
  have hdis : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hs i j h
    exact (hs j i h).symm
  calc
    _ = ∑ _i : Fin N, m := by simp
    _ ≤ ∑ i : Fin N, μ (F i) := Finset.sum_le_sum fun i _ => hm i
    _ = μ (⋃ i ∈ (Finset.univ : Finset (Fin N)), F i) :=
      (measure_biUnion_finset (fun _ _ _ _ hij => hdis hij) (fun i _ => ho i)).symm
    _ ≤ _ := measure_mono (iUnion₂_subset fun i _ => hb i)
end P21481
