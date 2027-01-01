import P21481.LateRankDrop
import P21481.LossThreshold
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem late_family_of_loss {μ : Measure E} [μ.IsAddHaarMeasure]
    (u : ℕ → EntirePotential μ) (hp : ∀ i, (u i).Pinched (1/2))
    {ξ : ℝ} (hx : 0 < ξ)
    (hl : ∀ i, ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, μ.real (sectionAt univ (u i).f t) ≤
      B*t^(1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹ - ξ))
    (U : ℕ → Set (E → ℝ)) (hu : ∀ i, (u i).f ∈ U i)
    (hrep : ∀ i, ∀ f ∈ U i, ∃ v : EntirePotential μ, v.f = f ∧ v.Pinched (1/2) ∧
      ∀ t > 0, μ.real (sectionAt univ f t) = μ.real (sectionAt univ (u i).f t)) :
    ∃ s : ℕ → ℝ, (∀ i, 0 < s i) ∧ (lateFamily U s).Nonempty ∧
      (∀ C ∈ lateFamily U s, longDimension C < Module.finrank ℝ E) ∧
      ∃ A ∈ lateFamily U s, 0 < longDimension A ∧
        ∀ B ∈ lateFamily U s, longDimension A ≤ longDimension B := by
  let ε := fun i : ℕ => 1/((i:ℝ)+1)
  have he (i : ℕ) : 0 < ε i := by unfold ε; positivity
  choose B hpos hB using hl
  choose s hs hv using fun i => loss_threshold hx (he i) (hB i)
  have hn := lateFamily_nonempty u (ε:=fun _ => 1/2) (fun _ => le_rfl) hp hu hs
  refine ⟨s,hs,hn,?_,lateFamily_min_dimension hn⟩
  intro C hc
  refine late_rank_drop μ hs he tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_ hc
  · intro i f hf
    obtain ⟨v,hv',hp',_⟩ := hrep i f hf
    exact ⟨v,hv',hp'⟩
  intro i f hf t ht
  obtain ⟨_,_,_,heq⟩ := hrep i f hf
  rw [heq _ ((hs i).trans_le ht)]
  exact hv i t ht

end P21481
