import P21481.OpenConjugate
import P21481.AeDiffConvexInterior
import P21481.MedianCompactImage
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}

/-- On the full slope image, almost every slope has a unique contact point.
Gradients of compact truncations eventually equal this point. -/
theorem entire_inverse_eventually (hc : ConvexOn ℝ univ f) :
    ∀ᵐ y ∂μ, ∀ x : E, y ∈ slopes univ f x →
      ∀ᶠ n : ℕ in atTop, gradient (openConjugate (closedBall (0:E) n) f) y = x := by
  have hfinite (n : ℕ) : FiniteConjugate (closedBall (0:E) n) f := by
    intro y
    have hcont := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
    obtain ⟨b,hb⟩ := (isCompact_closedBall (0:E) (n:ℝ)).bddAbove_image
      ((continuous_id.inner continuous_const).sub hcont :
        Continuous (fun z : E => ⟪z,y⟫ - f z)).continuousOn
    refine ⟨b, ?_⟩
    rintro _ ⟨z,rfl⟩
    exact hb ⟨z,z.property,rfl⟩
  have hd (n : ℕ) : ∀ᵐ y ∂μ,
      DifferentiableAt ℝ (openConjugate (closedBall (0:E) n) f) y := by
    have cv := open_conjugate_convex (hfinite n)
      ⟨0,mem_closedBall_self (Nat.cast_nonneg n)⟩
    simpa using ae_diff_convex_interior μ cv
  filter_upwards [ae_all_iff.mpr hd] with y hy
  intro x hx
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hmem : x ∈ closedBall (0:E) (n:ℝ) :=
    mem_closedBall_zero_iff.mpr (hN.le.trans (Nat.cast_le.mpr hn))
  exact gradient_eq_slope isOpen_univ (mem_univ y) (hy n)
    (open_conjugate_pair (hfinite n) hmem (fun z _ => hx z (mem_univ z))).2

theorem entire_inverse_selector (hc : ConvexOn ℝ univ f) :
    ∃ g : E → E, Measurable g ∧ ∀ᵐ y ∂μ, ∀ x : E, y ∈ slopes univ f x → g y = x := by
  classical
  let S := slopeImage univ f univ
  have hm : MeasurableSet S := by
    have he : S = ⋃ n : ℕ, slopeImage univ f (closedBall 0 n) := by
      ext y
      constructor
      · rintro ⟨x,_,hx⟩
        obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
        exact mem_iUnion.mpr ⟨n,x,mem_closedBall_zero_iff.mpr hn.le,hx⟩
      intro h
      obtain ⟨_,x,_,hx⟩ := mem_iUnion.mp h
      exact ⟨x,mem_univ x,hx⟩
    rw [he]
    exact MeasurableSet.iUnion fun n =>
      (compact_entire_slope_image (isCompact_closedBall _ _) hc).measurableSet
  let F := fun n : ℕ => S.indicator (gradient (openConjugate (closedBall (0:E) n) f))
  let g := fun y : E => if h : y ∈ S then Classical.choose h else (0:E)
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 (g y)) := by
    filter_upwards [entire_inverse_eventually μ hc] with y hy
    apply tendsto_const_nhds.congr'
    by_cases h : y ∈ S
    · filter_upwards [hy _ (Classical.choose_spec h).2] with n hn
      simp [F,g,h,hn]
    · simp [F,g,h]
  have hg : AEMeasurable g μ := aemeasurable_of_tendsto_metrizable_ae (atTop : Filter ℕ)
    (show ∀ n, AEMeasurable (F n) μ from fun n => ((gradient_measurable _).indicator hm).aemeasurable) hlim
  obtain ⟨g₀,hm₀,heq⟩ := hg
  refine ⟨g₀,hm₀,?_⟩
  filter_upwards [heq,entire_inverse_eventually μ hc] with y he hy
  intro x hx
  have h : y ∈ S := ⟨x,mem_univ x,hx⟩
  obtain ⟨n,hn,hn'⟩ := ((hy _ (Classical.choose_spec h).2).and (hy x hx)).exists
  rw [← he]
  simpa only [g,dite_eq_left h] using hn.symm.trans hn'
end P21481
