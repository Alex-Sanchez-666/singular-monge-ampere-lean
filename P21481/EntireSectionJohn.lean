import P21481.EntireMassBounds
import P21481.JohnCoordinates
import Mathlib.Analysis.Convex.Measure
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem entire_section_john {u : E → ℝ} {t ε : ℝ} (ht : 0 < t) (hε : ε ≤ 1/2)
    (hc : ConvexOn ℝ univ u) (hn : ∀ z, 0 ≤ u z)
    (hma : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal (1-ε) * singularRadialMeasure μ A ≤ μ (slopeImage univ u A)) :
    ∃ (L : E ≃ₗ[ℝ] E) (a : E),
      closedBall a 1 ⊆ L ⁻¹' sectionAt univ u t ∧
      L ⁻¹' sectionAt univ u t ⊆ closedBall (0:E) (2 * (Module.finrank ℝ E : ℝ)) := by
  let K := sectionAt univ u t
  have hk : IsCompact K := sectionAt_isCompact one_pos ht.le (subset_univ _)
    ((hc.continuousOn isOpen_univ).mono (subset_univ _))
  obtain ⟨M,hM,hb⟩ := hk.isBounded.exists_pos_norm_le
  have hr := div_pos ht hM
  have hs : slopeImage univ u (ball (0:E) (t/M)) ⊆ K := by
    rintro y ⟨x,hx,hy⟩
    apply section_level_test (fun z _ => hn z) ht (mem_univ x) _ hy
    intro p hp
    exact (real_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_right (hb p hp) (norm_nonneg x)).trans_lt
        (by rw [mul_comm]; exact (lt_div_iff₀ hM).mp (mem_ball_zero_iff.mp hx)))
  have hpos : 0 < μ K := by
    have h := (hma _ measurableSet_ball).trans (measure_mono hs)
    rw [singularRadialMeasure_ball μ hr] at h
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (ENNReal.ofReal_pos.mpr hr).ne') h
  have hcv : Convex ℝ K := sectionAt_convex _ _ _
  have hi : (interior K).Nonempty := by
    by_contra h
    have hf : K ⊆ frontier K := by
      intro x hx
      exact ⟨subset_closure hx,fun hx' => h ⟨x,hx'⟩⟩
    exact hpos.not_ge ((measure_mono hf).trans_eq (hcv.addHaar_frontier μ))
  obtain ⟨x,hx⟩ := hi
  obtain ⟨r,hr',hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have h0 : (0:E) ∈ K := fun z _ => by rw [inner_zero_left]; linarith [hn z]
  obtain ⟨L,a,ha,h1,h2⟩ := john_coordinates hk hcv h0 hr' hsub
  refine ⟨L,a,h1,?_⟩
  intro z hz
  have he := h2 hz
  rw [mem_closedBall] at he ⊢
  linarith [dist_triangle z a 0,dist_zero_right a]
end P21481
