import P21481.SymmetricJohn
import P21481.PairedSectionSlopes
import P21481.PairedSetVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem symmetric_section_product (μ : Measure E) [μ.IsAddHaarMeasure]
    {D S : Set E} {u : E → ℝ} {h : ℝ}
    (hc : ConvexOn ℝ D u) (hu : ContinuousOn u (closure S))
    (ho : IsOpen S) (hb : Bornology.IsBounded S) (hs : S ⊆ D) (hv : Convex ℝ S)
    (hz : (0:E) ∈ S) (h0 : u 0 = 0) (hh : 0 < h)
    (hn : ∀ x ∈ D, 0 ≤ u x) (hle : ∀ x ∈ S, u x ≤ h)
    (hf : ∀ z ∈ frontier S, h ≤ u z) (hsym : ∀ x ∈ S, -x ∈ S)
    (he : ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D u A) = singularRadialMeasure μ A) :
    let M := 2*(Module.finrank ℝ E : ℝ)
    let P := ENNReal.ofReal (h^Module.finrank ℝ E)
    P * (μ (closedBall (0:E) 1) * μ (closedBall (0:E) (1/(2*M)))) ≤
      μ (closure S) * singularRadialMeasure μ S ∧
    μ (closure S) * singularRadialMeasure μ S ≤
      2 * (P * (μ (closedBall (0:E) M) * μ (closedBall (0:E) 2))) := by
  intro M P
  have hm : 0 < M := by
    have : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold M
    positivity
  have hi : (0:E) ∈ interior (closure S) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (ho.mem_nhds hz) subset_closure)
  obtain ⟨L,h1,h2⟩ := symmetric_john hb.isCompact_closure hv.closure hi
    (fun _ hx => MapsTo.closure (show MapsTo (fun y => -y) S S from fun y hy => hsym y hy)
      continuous_neg hx)
  obtain ⟨T,_,hp,_⟩ := paired_coordinates L hh one_pos
  obtain ⟨ha,hb'⟩ := paired_section_slopes hc hu hb.isCompact_closure hs hv hz h0 hh
    hn hle hf L T hp hm h1 h2
  have hk : closure S ⊆ L '' closedBall (0:E) M := by
    intro x hx
    obtain ⟨y,rfl⟩ := L.surjective x
    exact ⟨y,h2 hx,rfl⟩
  constructor
  · unfold P
    rw [← paired_set_volume μ L T hh hp,← he S hs ho.measurableSet]
    exact mul_le_mul (measure_mono (image_subset_iff.mpr h1)) (measure_mono ha) (by positivity) (by positivity)
  unfold P
  rw [← paired_set_volume μ L T hh hp,radial_half_section μ hs hv hz ho he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (measure_mono hk) (measure_mono hb') (by positivity) (by positivity)) (by positivity)

end P21481
