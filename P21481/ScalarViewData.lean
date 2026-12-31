import P21481.ScalarCoordinates
import P21481.ScalarMeasureLimit
import P21481.ScalarSectionRadius
import P21481.ProjectedScaleTransfer
import P21481.SectionFunctionalScale
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped Pointwise ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

/-- Scalar dilation preserves the reference law in the limit, and
the two scaling factors in the section functional cancel exactly. -/
theorem scalar_view_data (μ : Measure E) [μ.IsAddHaarMeasure]
    (u : ℕ → E → ℝ) (ν : ℕ → Measure E)
    (hν : ∀ i S, MeasurableSet S → ν i S = μ (slopeImage univ (u i) S))
    {ε t : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (ht : ∀ i, 0 < t i)
    (hm : ∀ i S, MeasurableSet S →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ S ≤ ν i S ∧
      ν i S ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ S)
    {β γ : ℝ} (hβ : β = ((Module.finrank ℝ E:ℝ)+1)⁻¹) (hγ : γ = 1-β) :
    let f := fun i x => u i (t i ^ γ • x) / t i
    ∃ σ : ℕ → Measure E, CompactTestLimit σ (singularRadialMeasure μ) ∧
      (∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (f i) S)) ∧
      (∀ i v, sectionAt univ (f i) v = (t i ^ β)⁻¹ • sectionAt univ (u i) (t i*v)) ∧
      ∀ i v, 0 < v → ∀ K A : NonemptyCompacts E,
        (A:Set E) = (t i ^ β)⁻¹ • (K:Set E) →
        sectionFunctional μ (ν i) (u i) K β γ (t i*v) =
          sectionFunctional μ (σ i) (f i) A β γ v := by
  intro f
  choose T L hT hL hp hv using fun i => scalar_coordinates (E := E) (ht i) hβ hγ
  let σ := fun i => (ENNReal.ofReal (volumeFactor (L i)))⁻¹ • (ν i).map (T i).symm
  have hf (i) : f i = fun z => u i (T i z) / t i := by
    funext z
    rw [hT]
  have hs (i) (S : Set E) (hS : MeasurableSet S) :
      σ i S = μ (slopeImage univ (fun z => u i (T i z) / t i) S) :=
    (projected_slope_measure μ (T i) (L i) (ht i) (hp i) (u i) (ν i) (hν i) hS).symm
  have hpre (i) := scalar_preimage (L i) (Real.rpow_pos_of_pos (ht i) β) (hL i)
  refine ⟨σ,scalar_measure_limit μ T L (fun i => Real.rpow_pos_of_pos (ht i) γ) hT hv he ν hm,?_,?_,?_⟩
  · intro i S hS
    rw [hf]
    exact hs i S hS
  · intro i v
    rw [hf,← hpre]
    simpa only [preimage_univ] using sectionAt_coord_change (T i) (L i) (ht i) (hp i) univ (u i) v
  intro i v hv' K A hA
  rw [← hpre] at hA
  rw [hf]
  simpa only [hv i,div_self (Real.rpow_pos_of_pos (ht i) γ).ne',div_one] using
    section_functional_scale μ (T i) (L i) (ht i) (hp i) (K := K) (A := A)
      hA hv' (hν i) (hs i) β γ

end P21481
