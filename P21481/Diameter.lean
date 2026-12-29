import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import P21481.Cutoff
import P21481.Regions

open MeasureTheory Metric Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem region_radius {S : E → Set E} {K α : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ α)
    (h : ∀ᶠ x in 𝓝 (0:E), ∀ y ∈ S x, ‖y‖ ≤ K * ‖x‖ ^ α) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), slopeRegion S r ⊆ closedBall 0 (K * r ^ α) := by
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with r hr
  rintro y ⟨x,hx,hy⟩
  rw [mem_closedBall, dist_zero_right]
  exact (hb (y := x) (by simpa using hx.trans_lt hr) y hy).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg x) hx ha) hK)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Ball comparison for arbitrary bounded sets, with no measurability
or convexity requirement on the slope image. -/
theorem volume_diameter (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : Bornology.IsBounded s) (h0 : (0:E) ∈ s) :
    μ.real s ≤ diam s ^ Module.finrank ℝ E * μ.real (ball 0 1) := by
  rw [← μ.addHaar_real_closedBall (0:E) diam_nonneg]
  refine measureReal_mono ?_ measure_closedBall_lt_top.ne
  intro x hx
  exact mem_closedBall.mpr (dist_le_diam_of_mem hs hx h0)

theorem diameter_lower (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : Bornology.IsBounded s) (h0 : (0:E) ∈ s)
    {d : ℕ} (hd : 0 < d) (he : Module.finrank ℝ E = d)
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hvol : c * r ≤ μ.real s) (hball : 0 < μ.real (ball (0:E) 1)) :
    (c / μ.real (ball (0:E) 1)) ^ (1 / (d:ℝ)) * r ^ (1 / (d:ℝ)) ≤ diam s := by
  have h := hvol.trans (volume_diameter μ hs h0)
  rw [he, ← div_le_iff₀ hball, mul_div_right_comm] at h
  have h' := Real.rpow_le_rpow (by positivity) h (show 0 ≤ 1 / (d:ℝ) by positivity)
  rwa [Real.mul_rpow (by positivity) hr, ← Real.rpow_natCast_mul diam_nonneg,
    mul_one_div_cancel (by positivity : (d:ℝ) ≠ 0), Real.rpow_one] at h'

/-- Final two-sided diameter estimate of th:local, conditional only on the
normalized section bound and the lower mass estimate on rank balls. -/
theorem local_diameter (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} {u : E → ℝ} {d : ℕ} (hd : 0 < d) (he : Module.finrank ℝ E = d)
    {A T c : ℝ} (hA : 0 ≤ A) (hT : 0 < T) (hc : 0 < c)
    (sections : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ sectionAt D u t, ‖p‖ ^ (d+1) ≤ A * t)
    (hD : D ∈ 𝓝 (0:E)) (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z)
    (hm : ∀ᶠ r in 𝓝[>] (0:ℝ), c * r ≤ μ.real (slopeRegion (slopes D u) r)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      (c / μ.real (ball (0:E) 1)) ^ (1 / (d:ℝ)) * r ^ (1 / (d:ℝ)) ≤
        diam (slopeRegion (slopes D u) r) ∧
      diam (slopeRegion (slopes D u) r) ≤
        2 * A ^ (1 / (d:ℝ)) * r ^ (1 / (d:ℝ)) := by
  have h := rates_near_zero hd hA hT sections hD hu hn
  have hb := region_radius (S := slopes D u) (K := A ^ (1 / (d:ℝ)))
    (α := 1 / (d:ℝ)) (by positivity) (by positivity)
    (h.mono fun x hx y hy => (hx y hy).1)
  filter_upwards [hm, hb, self_mem_nhdsWithin] with r hr sub hpos
  have hr0 : 0 < r := hpos
  have h0 : (0:E) ∈ slopes D u 0 := by
    intro z hz
    simpa [hu] using hn z hz
  have hball : 0 < μ.real (ball (0:E) 1) := by
    exact ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne' (by finiteness)
  refine ⟨diameter_lower μ (isBounded_closedBall.subset sub)
    (zeroValue_subset_slopeRegion _ hr0.le h0) hd he hc.le hr0.le hr hball, ?_⟩
  rw [mul_assoc]
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  have hx0 := mem_closedBall.mp (sub hx)
  have hy0 := mem_closedBall.mp (sub hy)
  linarith [dist_triangle_right x y (0:E)]

end P21481
