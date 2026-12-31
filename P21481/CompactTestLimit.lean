import P21481.CompactEventualAgreement
import P21481.RestrictLocalTests
import P21481.StableSlopeRegions
import P21481.CutIntegral
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace P21481
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

def CompactTestLimit (σ : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ g : X → ℝ, Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (g x) ∂σ i) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂μ))

variable [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
  {σ τ : ℕ → Measure X} {μ ν : Measure X} [Measure.InnerRegular μ] [Measure.OuterRegular ν]

theorem CompactTestLimit.le (hs : CompactTestLimit σ μ) (ht : CompactTestLimit τ ν)
    (h : ∀ i, σ i ≤ τ i) : μ ≤ ν := by
  rw [← Measure.restrict_univ (μ := μ)]
  apply restrict_le_of_local_tests isOpen_univ
  intro K _ _
  refine ⟨univ,isOpen_univ,subset_univ _,?_⟩
  intro g hg hc hn _
  exact le_of_tendsto_of_tendsto (hs g hg hc hn) (ht g hg hc hn)
    (Eventually.of_forall fun i => lintegral_mono' (h i) le_rfl)

theorem CompactTestLimit.local_le (hs : CompactTestLimit σ μ) (ht : CompactTestLimit τ ν)
    {D : Set X} (hd : IsOpen D)
    (h : ∀ x ∈ D, ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, (σ i).restrict U = (τ i).restrict U) :
    μ.restrict D ≤ ν := by
  apply restrict_le_of_local_tests hd
  intro K hK hk
  obtain ⟨L,hl,_,hkl,hld⟩ := exists_compact_closed_between hk hd hK
  have he := compact_eventual_agreement σ τ hl (fun x hx => h x (hld hx))
  refine ⟨interior L,isOpen_interior,hkl,?_⟩
  intro g hg hc hn hz
  have hsub : Function.support (fun x => ENNReal.ofReal (g x)) ⊆ L := by
    intro x hx
    by_contra hx'
    apply hx
    simp only [hz x (fun h' => hx' (interior_subset h')),ENNReal.ofReal_zero]
  apply le_of_tendsto_of_tendsto (hs g hg hc hn) (ht g hg hc hn)
  filter_upwards [he] with i hi
  rw [← setLIntegral_eq_of_support_subset (μ := σ i) hsub,
    ← setLIntegral_eq_of_support_subset (μ := τ i) hsub,hi]

end P21481
