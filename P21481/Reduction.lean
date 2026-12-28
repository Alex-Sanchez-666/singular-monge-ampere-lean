import P21481.Comparison
import P21481.Support
import P21481.Diameter
import P21481.Derivative
open MeasureTheory Metric Filter Topology
namespace P21481

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The outstanding section estimate for normalized potentials. -/
def SectionEstimate (μ : Measure E) (d : ℕ) : Prop :=
  ∀ (D : Set E) (v : E → ℝ), IsOpen D → (0:E) ∈ D → ConvexOn ℝ D v →
    v 0 = 0 → (∀ z ∈ D, 0 ≤ v z) → ComparableMA μ D v →
    ∃ A T : ℝ, 0 < A ∧ 0 < T ∧
      ∀ t ∈ Set.Icc 0 T, ∀ p ∈ sectionAt D v t, ‖p‖ ^ (d+1) ≤ A * t

/-- Local theorem of introduction.tex, with a finite convex potential on
an open neighborhood and a common constant for its pointwise estimates. -/
def LocalRegularity (μ : Measure E) (d : ℕ) : Prop :=
  ∀ (D : Set E) (u : E → ℝ), IsOpen D → (0:E) ∈ D → ConvexOn ℝ D u →
    ComparableMA μ D u →
    ∃ (m : E) (K a b : ℝ), 0 < K ∧ 0 < a ∧ 0 < b ∧
      HasFDerivAt u (innerSL ℝ m) 0 ∧
      (∀ᶠ x in 𝓝 (0:E), 0 ≤ normalized u m x ∧
        normalized u m x ≤ K * ‖x‖ ^ (1 + 1 / (d:ℝ)) ∧
        ∀ y ∈ slopes D u x, ‖y - m‖ ≤ K * ‖x‖ ^ (1 / (d:ℝ))) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),
        a * r ^ (1 / (d:ℝ)) ≤ diam (slopeRegion (slopes D u) r) ∧
        diam (slopeRegion (slopes D u) r) ≤ b * r ^ (1 / (d:ℝ))

theorem local_of_section_estimate [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {d : ℕ} (hd : 2 ≤ d) (he : Module.finrank ℝ E = d) (estimate : SectionEstimate μ d) :
    LocalRegularity μ d := by
  intro D u ho hz hc hma
  obtain ⟨m,hm⟩ := slopes_nonempty ho hc hz
  let v := normalized u m
  have hv : ConvexOn ℝ D v := normalized_convex hc m
  have hv0 : v 0 = 0 := normalized_zero u m
  have hn : ∀ z ∈ D, 0 ≤ v z := normalized_nonneg hm
  have hmv : ComparableMA μ D v := comparable_normalized hma m
  obtain ⟨A,T,hA,hT,hs⟩ := estimate D v ho hz hv hv0 hn hmv
  have hD := ho.mem_nhds hz
  have hdp : 0 < d := by omega
  have hne : ∀ᶠ x in 𝓝 (0:E), (slopes D v x).Nonempty := by
    filter_upwards [hD] with x hx using slopes_nonempty ho hv hx
  obtain ⟨c,C,hc0,_,hmass⟩ := region_mass hmv
  have hb : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne' (by finiteness)
  let K := A ^ (1 / (d:ℝ))
  have hK : 0 < K := Real.rpow_pos_of_pos hA _
  refine ⟨m,K,(c / μ.real (ball (0:E) 1)) ^ (1 / (d:ℝ)),2*K,hK,by positivity,
    by positivity,derivative_normalized (derivative_of_sections hdp hA.le hT hs hD hv0 hn hne),?_,?_⟩
  · filter_upwards [hD, hne, rates_near_zero hdp hA.le hT hs hD hv0 hn] with x hx hex hr
    obtain ⟨p,hp⟩ := hex
    refine ⟨hn x hx,(hr p hp).2,?_⟩
    intro y hy
    exact (hr (y-m) ((slope_normalized_iff D u m x _).mpr (by simpa using hy))).1
  · have h := local_diameter μ hdp he hA.le hT hc0 hs hD hv0 hn
      (hmass.mono fun _ h => h.1)
    filter_upwards [h] with r hr
    simpa only [v,diameter_normalized] using hr
end P21481
