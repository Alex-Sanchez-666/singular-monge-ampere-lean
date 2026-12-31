import P21481.CompactTestBetween
import P21481.StableSlopeRegions
import P21481.CutIntegral
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace P21481
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

variable [BorelSpace X] [T2Space X] [LocallyCompactSpace X]

theorem restrict_le_of_local_tests {μ ν : Measure X}
    [Measure.InnerRegular μ] [Measure.OuterRegular ν] {D : Set X} (hd : IsOpen D)
    (ht : ∀ K ⊆ D, IsCompact K → ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      ∀ g : X → ℝ, Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
        (∀ x ∉ U, g x = 0) →
        (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν) :
    μ.restrict D ≤ ν := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.restrict_apply hS]
  by_contra! he
  obtain ⟨K,hK,hk,hlt⟩ := (hS.inter hd.measurableSet).exists_lt_isCompact he
  obtain ⟨V,hs,hv,hsmall⟩ := Set.exists_isOpen_lt_of_lt S (μ K) hlt
  obtain ⟨U,hu,hku,hg⟩ := ht K (hK.trans inter_subset_right) hk
  obtain ⟨g,hc,hcs,hn,hz,hb⟩ := compact_test_between hk (hu.inter hv)
    (subset_inter hku ((hK.trans inter_subset_left).trans hs))
  have hij := hg g hc hcs hn (fun x hx => hz x fun h => hx h.1)
  exact hsmall.not_ge ((hb μ).1.trans (hij.trans ((hb ν).2.trans (measure_mono inter_subset_right))))

end P21481
