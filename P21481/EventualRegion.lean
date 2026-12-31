import P21481.CutIntegral
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def eventualRegion {X : Type*} (A : ℕ → Set X) : Set X := {x | ∀ᶠ n in atTop, x ∈ A n}

theorem eventualRegion_measurable {X : Type*} [MeasurableSpace X] {A : ℕ → Set X}
    (ha : ∀ i, MeasurableSet (A i)) : MeasurableSet (eventualRegion A) := by
  have he : eventualRegion A = ⋃ n : ℕ, ⋂ m ≥ n, A m := by
    ext x
    simp only [eventualRegion,mem_ofPred_eq,eventually_atTop,mem_iUnion,mem_iInter]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => ha m

theorem eventualRegion_le {X : Type*} [MeasurableSpace X] {A : ℕ → Set X}
    {ρ ν : Measure X} (νn : ℕ → Measure X)
    (h : ∀ n, ρ.restrict (A n) ≤ νn n)
    (ht : ∀ S, MeasurableSet S → Tendsto (fun n => νn n S) atTop (𝓝 (ν S))) :
    ρ.restrict (eventualRegion A) ≤ ν := by
  apply Measure.le_iff.mpr
  intro S hS
  let F := fun n : ℕ => S ∩ ⋂ m ≥ n, A m
  have hm : Monotone F := by
    intro i j hij x hx
    exact ⟨hx.1,mem_iInter₂.mpr fun m h => mem_iInter₂.mp hx.2 m (hij.trans h)⟩
  have he : S ∩ eventualRegion A = ⋃ n, F n := by
    ext x
    simp only [F,mem_inter_iff,eventualRegion,mem_ofPred_eq,eventually_atTop,mem_iUnion,
      mem_iInter,← exists_and_left]
  rw [Measure.restrict_apply hS,he,hm.measure_iUnion]
  apply iSup_le
  intro n
  apply ge_of_tendsto (ht S hS)
  filter_upwards [eventually_ge_atTop n] with i hi
  apply le_trans _ (h i S)
  rw [Measure.restrict_apply hS]
  exact measure_mono fun x hx => ⟨hx.1,mem_iInter₂.mp hx.2 i hi⟩

end P21481
