import P21481.DirStationarity
import P21481.DirSourceMeasure
import P21481.ZeroBoundaryConvex
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {u f : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Euler equation for continuous interior variations. The conclusion
identifies the actual slope image on every measurable subset. -/
theorem dir_euler_measure {S : Set E} (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hn : S.Nonempty) (ν : Measure E) [IsFiniteMeasure ν]
    (hu : ContinuousOn u (closure S)) (hc : ConvexOn ℝ (closure S) u)
    (hmin : ∀ g : E → ℝ, ContinuousOn g (closure S) → ∀ A : Set E, IsCompact A →
      A ⊆ interior (closure S) → (∀ x ∈ closure S, x ∉ A → g x = 0) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∫ x, g x ∂ν) * t ≤ ∫ y, openConjugate (closure S) (fun x => u x - t * g x) y -
        openConjugate (closure S) u y ∂μ) :
    ∀ A ⊆ S, MeasurableSet A → μ (slopeImage S u A) = ν A := by
  have hk := hb.isCompact_closure
  have hn' := hn.mono (subset_closure : S ⊆ closure S)
  have hs : S ⊆ interior (closure S) := ho.subset_interior_iff.mpr subset_closure
  let σ := μ.map (gradient (openConjugate (closure S) u))
  have he : σ.restrict S = ν.restrict S := by
    apply dir_measure_tests ho subset_closure hk
    · intro A ha hA
      exact dir_push_finite μ hk hn' hu hA (ha.trans hs)
    intro g hg A ha hA hz
    unfold σ
    rw [integral_map (gradient_measurable _).aemeasurable hg.aestronglyMeasurable]
    exact dir_stationarity μ ν hk hn' hu hmin hg.continuousOn ha (hA.trans hs)
      (fun x _ => hz x)
  intro A ha hA
  have he' := congrArg (fun ρ : Measure E => ρ A) he
  change σ.restrict S A = ν.restrict S A at he'
  unfold σ at he'
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,inter_eq_self_of_subset_left ha,
    dir_push_mass μ hk hn' hu hA,inter_eq_self_of_subset_left (ha.trans subset_closure)] at he'
  rw [slopeImage_restrict hc subset_closure (by rwa [ho.interior_eq])]
  exact he'

/-- It suffices to minimize against compact interior variations for a
finite measure carried by the open domain. -/
theorem dirichlet_of_variational_existence
    (hex : ∀ S : Set E, IsOpen S → Bornology.IsBounded S → S.Nonempty → Convex ℝ S →
      ∀ ν : Measure E, IsFiniteMeasure ν → ν Sᶜ = 0 →
      ∃ v : E → ℝ, ConvexOn ℝ (closure S) v ∧ ContinuousOn v (closure S) ∧
        (∀ x ∈ frontier S, v x = 0) ∧
        ∀ g : E → ℝ, ContinuousOn g (closure S) → ∀ A : Set E, IsCompact A →
        A ⊆ interior (closure S) → (∀ x ∈ closure S, x ∉ A → g x = 0) →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
        (∫ x, g x ∂ν) * t ≤ ∫ y, openConjugate (closure S) (fun x => v x - t * g x) y -
          openConjugate (closure S) v y ∂μ) :
    AlexandrovDirichlet μ := by
  intro S ho hb hn hc D hd hs W hw
  obtain ⟨ν,hν,hz,he⟩ := dir_source_measure μ ho hb hn hd hs hw
  obtain ⟨v,hv,ht,hf,hm⟩ := hex S ho hb hn hc ν hν hz
  exact ⟨v,⟨hv.subset subset_closure hc,ht,hf⟩,fun A ha hA =>
    (dir_euler_measure μ ho hb hn ν ht hv hm A ha hA).trans (he A ha hA)⟩
end P21481
