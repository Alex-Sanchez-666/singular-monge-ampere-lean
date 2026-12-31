import P21481.ShiftedInterior
import P21481.ProjectedSlabBound
import P21481.ProjectedConjugate
import P21481.Dyadic
import P21481.Contract
import P21481.SectionRankTail
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem shifted_volume_slab (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} {f : E → ℝ} {K : Set E} (hk : Convex ℝ K)
    (hi : interior K ⊆ D) (hz : (0:E) ∈ K) {y : E} (hy : y ∈ K)
    {v δ : ℝ} (hc : ConvexOn ℝ (interior K) f) (hb : ∀ x ∈ interior K, 0 ≤ f x ∧ f x ≤ v)
    (hf : μ K ≠ ∞) {ρ : Measure E} (hl : (μ.restrict D).map (gradient f) = ρ)
    (hs : ρ (rankSlab y δ v) ≠ ∞) :
    (1/2:ℝ) ^ Module.finrank ℝ E * μ.real K ≤
    ρ.real (rankSlab y δ v) + μ.real ({x | δ ≤ ‖gradient f x‖} ∩ interior K) := by
  let U := (fun x : E => (1/2:ℝ) • (x+(1/2:ℝ) • y)) '' interior K
  let S := gradient f ⁻¹' rankSlab y δ v ∩ D
  let A := {x | δ ≤ ‖gradient f x‖} ∩ interior K
  have he : ρ (rankSlab y δ v) = μ S := by
    rw [← hl,Measure.map_apply (gradient_measurable _) (rankSlab_measurable _ _ _),
      Measure.restrict_apply ((gradient_measurable _ ) (rankSlab_measurable _ _ _))]
  have hu : ∀ᵐ x ∂μ, x ∈ U → x ∈ S ∪ A := by
    filter_upwards [ae_diff_convex_interior μ hc] with x hx hx'
    obtain ⟨z,hz',rfl⟩ := hx'
    obtain ⟨h₁,h₂,h₃⟩ := shifted_interior hk hz hy hz'
    have hp := gradient_slope isOpen_interior hc h₁ (hx (by rwa [isOpen_interior.interior_eq]))
    rcases lt_or_ge ‖gradient f ((1/2:ℝ) • (z+(1/2:ℝ) • y))‖ δ with h|h
    · exact Or.inl ⟨⟨h,shifted_slope_slab hb h₁ hp h₂ h₃⟩,hi h₁⟩
    exact Or.inr ⟨h,h₁⟩
  have hfin : μ (S ∪ A) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨he ▸ hs,ne_top_of_le_ne_top hf (measure_mono (inter_subset_right.trans interior_subset))⟩)
      (measure_union_le _ _)
  have hvol : μ.real U ≤ μ.real S + μ.real A :=
    (ENNReal.toReal_mono hfin (measure_mono_ae hu)).trans (measureReal_union_le S A)
  have hi' : K =ᵐ[μ] interior K := by
    have ha : ∀ᵐ x ∂μ, x ∉ frontier K := by rw [ae_iff]; simpa using hk.addHaar_frontier μ
    filter_upwards [ha] with x hx
    apply propext
    exact ⟨fun h => Classical.byContradiction fun hn => hx ⟨subset_closure h,hn⟩,fun h => interior_subset h⟩
  unfold U at hvol
  rw [measureReal_midpoint_image,measureReal_def,← measure_congr hi'] at hvol
  rw [measureReal_def,measureReal_def,he]
  exact hvol

end P21481
