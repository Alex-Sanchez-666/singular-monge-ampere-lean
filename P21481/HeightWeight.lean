import P21481.FiberVolumePosFinite
import P21481.FiberHaar
import P21481.LimitHeightMemIff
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

noncomputable def fiberWeight (κ : Measure F) (e : (V × F) ≃L[ℝ] E)
    (D : Set E) (c : ℝ≥0∞) (z : V) := c * κ {q : F | e (z,q) ∈ D}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ F] [BorelSpace F] in
theorem height_weight_pos_finite (κ : Measure F) [κ.IsAddHaarMeasure]
    (e : (V × F) ≃L[ℝ] E) {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun t => (B t : Set E)) (Ioi 0))
    {G : V → ℝ} (hg : ∀ z q, e (z,q) ∈ heightDomain B → limitHeight B (e (z,q)) = G z)
    {c : ℝ≥0∞} (hc : 0 < c) (hf : c ≠ ∞)
    {z : V} (hz : ∃ q, e (z,q) ∈ heightDomain B) :
    0 < fiberWeight κ e (heightDomain B) c z ∧ fiberWeight κ e (heightDomain B) c z ≠ ∞ := by
  obtain ⟨v,hv,hg'⟩ := exists_gt (max (0:ℝ) (G z)) |>.imp fun _ h => max_lt_iff.mp h
  have hb (q : F) (hq : e (z,q) ∈ heightDomain B) : e (z,q) ∈ (B v : Set E) := by
    have he := hg z q hq
    obtain ⟨t,ht,hh⟩ := hq
    by_contra hn
    exact hg'.not_ge ((height_layer_floor B hm ht (interior_subset hh) (Or.inr ⟨hv,hn⟩)).trans he.le)
  obtain ⟨h1,h2⟩ := fiber_volume_pos_finite κ e (heightDomain_open B) hz (B v).isCompact hb
  exact ⟨ENNReal.mul_pos hc.ne' h1.ne',ENNReal.mul_ne_top hf h2⟩

end P21481
