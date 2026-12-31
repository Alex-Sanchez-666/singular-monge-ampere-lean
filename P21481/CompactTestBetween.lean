import P21481.StableSlopeRegions
import P21481.CutIntegral
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace P21481
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

variable [BorelSpace X] [T2Space X] [LocallyCompactSpace X]

theorem compact_test_between {K U : Set X} (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ g : X → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x ∉ U, g x = 0) ∧ ∀ μ : Measure X,
      μ K ≤ (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ∧ (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ μ U := by
  obtain ⟨g,hg,hz,hc,hr⟩ := exists_continuous_one_zero_of_isCompact hk ho.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hs)
  refine ⟨g,g.continuous,hc,fun x => (hr x).1,fun x hx => hz hx,?_⟩
  intro μ
  constructor
  · rw [← setLIntegral_one,← lintegral_indicator hk.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · simp [indicator_of_mem hx,hg hx]
    rw [indicator_of_notMem hx]
    exact bot_le
  rw [← setLIntegral_one,← lintegral_indicator ho.measurableSet]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    simpa using ENNReal.ofReal_le_ofReal (hr x).2
  simp [indicator_of_notMem hx,hz (show x ∈ Uᶜ from hx)]

end P21481
