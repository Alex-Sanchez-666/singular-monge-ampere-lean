import P21481.LargeHeightBall
import P21481.TwoVolumeBounds
import P21481.HeightLimit
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]



theorem height_exhaustion (μ : Measure E) [μ.IsAddHaarMeasure] (ρ : Measure E)
    {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun t => (B t : Set E)) (Ioi 0))
    (hc : ∀ t > 0, Convex ℝ (B t : Set E))
    (F : E → E) (hf : Measurable F)
    (hu : ∀ S : Set E, MeasurableSet S → ∀ v : ℝ, 0 < v →
      μ (F ⁻¹' S ∩ (B v : Set E)) ≤ ρ S)
    (hl : ∀ S : Set E, MeasurableSet S → ∀ M : ℝ, ∃ v : ℝ, 0 < v ∧
      ρ (S ∩ ball 0 M) ≤ μ (F ⁻¹' S ∩ (B v : Set E))) :
    (μ.restrict (heightDomain B)).map F = ρ := by
  ext1 S hs
  rw [Measure.map_apply hf hs,Measure.restrict_apply (hf hs)]
  apply le_antisymm
  · let U := fun n : ℕ => F ⁻¹' S ∩ (B (n+1) : Set E)
    have hU : Monotone U := by
      intro i j hij
      exact inter_subset_inter_right _ (hm (show (0:ℝ) < i+1 by positivity)
        (show (0:ℝ) < j+1 by positivity) (by gcongr))
    have hsub : F ⁻¹' S ∩ heightDomain B ⊆ ⋃ n, U n := by
      rintro x ⟨hx,v,hv,hy⟩
      obtain ⟨n,hn⟩ := exists_nat_gt v
      have hh : v < (n:ℝ)+1 := by linarith
      exact mem_iUnion.mpr ⟨n,hx,hm hv (hv.trans hh) hh.le (interior_subset hy)⟩
    refine (measure_mono hsub).trans ?_
    rw [hU.measure_iUnion]
    exact iSup_le fun n => hu S hs _ (by positivity)
  let U := fun n : ℕ => S ∩ ball (0:E) (n:ℝ)
  have hU : Monotone U := fun _ _ h => inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr h))
  have hsub : S ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨n,hx,mem_ball_zero_iff.mpr hn⟩
  refine (measure_mono hsub).trans ?_
  rw [hU.measure_iUnion]
  apply iSup_le
  intro n
  obtain ⟨v,hv,hv'⟩ := hl S hs n
  refine hv'.trans (measure_mono_ae ?_)
  have ha : ∀ᵐ y ∂μ, y ∉ frontier (B v : Set E) := by
    rw [ae_iff]
    simpa using (hc v hv).addHaar_frontier μ
  filter_upwards [ha] with y hy h
  exact ⟨h.1,v,hv,Classical.byContradiction fun hn => hy ⟨subset_closure h.2,hn⟩⟩

end P21481
