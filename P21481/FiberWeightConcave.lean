import P21481.OpenBrunnMinkowski
import P21481.ProjectedWeight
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


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ F] [BorelSpace F] in
theorem fiber_weight_concave (κ : Measure F) (bm : OpenBrunnMinkowski κ)
    (e : (V × F) ≃L[ℝ] E) {D : Set E} (ho : IsOpen D) (hc : Convex ℝ D)
    {O : Set V} (hO : Convex ℝ O) (hn : ∀ z ∈ O, ∃ q, e (z,q) ∈ D)
    (hf : ∀ z ∈ O, κ {q : F | e (z,q) ∈ D} ≠ ∞)
    (c : ℝ≥0∞) (hd : 0 < Module.finrank ℝ F) :
    ConcaveOn ℝ O (fun z => (fiberWeight κ e D c z).toReal ^ (Module.finrank ℝ F : ℝ)⁻¹) := by
  have hu (z : V) : IsOpen {q : F | e (z,q) ∈ D} :=
    ho.preimage (e.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨hO,?_⟩
  intro x hx y hy a b ha hb hab
  have hz := hO hx hy ha hb hab
  simp only [smul_eq_mul,fiberWeight]
  apply scale_root_inequality
  apply bm hd _ _ _ (hu x) (hu y) (hu _) (hn x hx) (hn y hy)
    (hf x hx) (hf y hy) (hf _ hz) a b ha hb hab
  intro p hp q hq
  have ht := hc (show e (x,p) ∈ D from hp) (show e (y,q) ∈ D from hq) ha hb hab
  rw [← map_smul,← map_smul,← map_add] at ht
  exact ht

end P21481
