import P21481.SectionPolarRadius
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a b : ℝ}

theorem section_depth_inradius (hR : 0 < R) {ε : ℝ} (he : 0 < ε)
    {B : ℝ≥0∞} (hf : B ≠ ⊤) :
    ∃ δ > (0:ℝ), ∀ (z : E) (D : Set E) (u : E → ℝ),
      IsOpen D → D ⊆ ball z R → ZeroBoundaryConvex D u → μ (slopeImage D u D) ≤ B →
      ∀ x ∈ D, u x ≤ -ε → ball x δ ⊆ D := by
  let r := ε/2/(2*R)
  have hr : 0 < r := by unfold r; positivity
  let V := μ.real (ball (0:E) (r/2))
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ 0 (half_pos hr)).ne'
    measure_ball_ne_top
  let L := B.toReal / V * (2*r) + 1
  have hl : 0 < L := by unfold L; positivity
  refine ⟨ε/2/L,by positivity,?_⟩
  intro w S v ho hout hu hm y hy hd
  let K := {q : E | ∀ t ∈ S, ⟪q,t-y⟫ ≤ r*(2*R)}
  have hK : K ⊆ slopeImage S v S := by
    intro q hq
    apply depth_tilt_slopes hu.1 hu.2.1 (isBounded_ball.subset hout).isCompact_closure
      Subset.rfl hy (show 0 < -v y by linarith) (neg_neg _).symm
      (fun t ht => (hu.2.2 t ht).ge)
    intro t ht
    have hh := hq t ht
    unfold r at hh
    rw [div_mul_cancel₀ _ (by positivity : 2*R ≠ 0)] at hh
    linarith
  have hk := (measure_mono hK).trans hm
  apply section_polar_inradius ho hu.1.1 hy hl
  intro q hq
  have hqK : q ∈ K := by
    unfold K r
    rw [div_mul_cancel₀ _ (by positivity : 2*R ≠ 0)]
    exact hq
  have hh := (packed_volume_le μ (ne_top_of_le_ne_top hf hk)
    (section_polar_convex S y _) hr (section_polar_ball hout hy hr) hqK).trans
      (ENNReal.toReal_mono hf hk)
  rw [sub_zero] at hh
  exact lt_add_of_le_of_pos ((div_le_iff₀ (by positivity : 0 < 2*r)).mp
    ((le_div_iff₀ hv).mpr hh)) one_pos
end P21481
