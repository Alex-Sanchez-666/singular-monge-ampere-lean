import P21481.RoundWeightedVolume
import P21481.ScaledRadialUnitSections
import P21481.NormalizedProjectedPotential
import P21481.MinimalExcludesLoss
import P21481.RadialOfNoLoss
import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise
variable [MeasurableSpace E] [BorelSpace E]

theorem least_power_laws (μ : Measure E) (W : Submodule ℝ E) [Nontrivial W]
    (ν : Measure W) [ν.IsAddHaarMeasure]
    {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ} {X : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hx : X ∈ lateFamily U s) (hmin : ∀ Y ∈ lateFamily U s, Module.finrank ℝ W ≤ longDimension Y)
    (B : ℝ → NonemptyCompacts E)
    (hr : ∀ u : EntirePotential ν, u.Pinched 0 → slopes univ u.f 0 = {0} →
      (univ ⊆ slopeImage univ u.f univ) →
      (∀ ξ > (0:ℝ), ¬ ∃ A > (0:ℝ), ∀ᶠ t : ℝ in atTop, ν.real (sectionAt univ u.f t) ≤
        A*t^(1 - ((Module.finrank ℝ W:ℝ)+1)⁻¹ - ξ)) →
      u.f = modelRadial (Module.finrank ℝ W) (ν.real (ball (0:W) 1)))
    (G : W → ℝ) (c d : ℝ≥0∞) :
    let F := openConjugate univ G
    let K := fun v : ℝ => {z | (z,v) ∈ closure {p : W × ℝ | p.1 ∈ (univ : Set W) ∧ G p.1 ≤ p.2}}
    ConvexOn ℝ univ G → (∀ v, (X v : Set E) = W.subtype '' K v.val) →
    (∀ v > 0, μ (B v : Set E) = c * ν (K v)) →
    0 < c → c ≠ ∞ → 0 < d → d ≠ ∞ →
    FiniteConjugate univ G → F 0 = 0 → (∀ x, 0 ≤ F x) → slopes univ F 0 = {0} →
    (∀ S, MeasurableSet S → c * ν (slopeImage univ F S) = d * singularRadialMeasure ν S) →
    let k := (Module.finrank ℝ W : ℝ)
    (∀ v, (X v : Set E) = W.subtype '' closedBall 0 ((1/2)*v.val^(k+1)⁻¹)) ∧
      ∀ v > 0, μ.real (B v : Set E) / μ.real (B 1 : Set E) = v^(k/(k+1)) := by
  intro F K hg he hv hc hc' hd hd' hf h0 hn hz hm k
  obtain ⟨b,hb,u,hp,hu⟩ := normalized_projected_potential ν hf hc hc' hd hd' h0 hn hm
  have hK (v) : K v = sectionAt univ (b • u.f) v :=
    (full_epigraph_section hg hf v).trans (by rw [hu])
  have hs (v) : (X v : Set E) = W.subtype '' sectionAt univ (b • u.f) v.val := by
    rw [he,hK]
  have hz' : slopes univ u.f 0 = {0} := by
    ext p
    rw [← scaled_support_iff hb,← hu,hz,mem_singleton_iff,mem_singleton_iff]
    simp [hb.ne']
  have hsur : univ ⊆ slopeImage univ u.f univ := by
    intro p _
    obtain ⟨x,_,hx'⟩ := (open_conjugate_range hf isOpen_univ hg univ_nonempty).1 (mem_univ (b • p))
    rw [hu] at hx'
    exact ⟨x,mem_univ _,(scaled_support_iff hb).mp hx'⟩
  have hu' := hr u hp hz' hsur (fun _ h => minimal_excludes_loss W ν hx hmin hb u hp hs h)
  have hi : Isometry W.subtype := fun _ _ => rfl
  have ht := lateFamily_unit_diameter hx
  rw [hs,hi.diam_image,hu'] at ht
  have hω : 0 < ν.real (ball (0:W) 1) :=
    ENNReal.toReal_pos (measure_ball_pos ν _ one_pos).ne' measure_ball_ne_top
  have hk (v) (h : 0 < v) : K v = closedBall (0:W) ((1/2)*v^(k+1)⁻¹) := by
    rw [hK,hu']
    exact scaled_radial_unit_sections Module.finrank_pos hω hb ht v h
  constructor
  · intro v
    rw [he,hk _ v.property]
  exact round_weighted_volume ν hc hc' (fun v => μ (B v : Set E))
    (fun v h => by rw [hv v h,hk v h])

end P21481
