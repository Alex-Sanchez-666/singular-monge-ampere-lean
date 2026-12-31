import P21481.HeightWeight
import P21481.ProjectedSublevel
import Mathlib.MeasureTheory.Measure.Haar.Unique
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open MeasureTheory.Measure
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem height_slicing_data (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure V) [ν.IsAddHaarMeasure] (κ : Measure F) [κ.IsAddHaarMeasure]
    (e : (V × F) ≃L[ℝ] E) {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun t => (B t : Set E)) (Ioi 0))
    {G : V → ℝ} (hg : ∀ z q, e (z,q) ∈ heightDomain B → limitHeight B (e (z,q)) = G z) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      (∀ S : Set E, MeasurableSet S → μ S = ∫⁻ z, c * κ {q : F | e (z,q) ∈ S} ∂ν) ∧
      ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v)) →
      Convex ℝ (B v : Set E) →
      μ (B v : Set E) =
        ∫⁻ z, {z | G z ≤ v}.indicator (fiberWeight κ e (heightDomain B) c) z ∂ν := by
  obtain ⟨c,hc,hf,hs⟩ := fiber_haar μ ν κ e
  refine ⟨c,hc,hf,hs,?_⟩
  intro v hv ht hconv
  have ha : ∀ᵐ y ∂μ, y ∉ frontier (B v : Set E) := by
    rw [ae_iff]
    simpa using hconv.addHaar_frontier μ
  have he : (B v : Set E) =ᵐ[μ] (heightDomain B ∩ (B v : Set E)) := by
    filter_upwards [ha] with y hy
    apply propext
    refine ⟨fun h => ⟨⟨v,hv,?_⟩,h⟩,fun h => h.2⟩
    exact Classical.byContradiction fun hn => hy ⟨subset_closure h,hn⟩
  rw [measure_congr he,hs _ ((heightDomain_open B).measurableSet.inter (B v).isCompact.measurableSet)]
  apply lintegral_congr
  intro z
  have heq : {q : F | e (z,q) ∈ heightDomain B ∩ (B v : Set E)} =
      {q : F | e (z,q) ∈ heightDomain B ∧ G z ≤ v} := by
    ext q
    simp only [mem_ofPred_eq,mem_inter_iff]
    exact and_congr_right fun h => by rw [limit_height_mem_iff hm hv ht h,hg z q h]
  rw [heq]
  by_cases h : G z ≤ v <;> simp [h,fiberWeight]

theorem height_slicing (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure V) [ν.IsAddHaarMeasure] (κ : Measure F) [κ.IsAddHaarMeasure]
    (e : (V × F) ≃L[ℝ] E) {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun t => (B t : Set E)) (Ioi 0))
    {G : V → ℝ} (hg : ∀ z q, e (z,q) ∈ heightDomain B → limitHeight B (e (z,q)) = G z) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v)) →
      Convex ℝ (B v : Set E) →
      μ (B v : Set E) =
        ∫⁻ z, {z | G z ≤ v}.indicator (fiberWeight κ e (heightDomain B) c) z ∂ν := by
  obtain ⟨c,hc,hf,_,hs⟩ := height_slicing_data μ ν κ e hm hg
  exact ⟨c,hc,hf,hs⟩

end P21481
