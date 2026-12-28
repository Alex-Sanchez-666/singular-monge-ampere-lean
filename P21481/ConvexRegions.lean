import P21481.Graph
import P21481.Support

/-!
The compact-set assertion in Lemma regions, specialized to a finite convex
potential on an open neighborhood of zero.
-/
namespace P21481
open Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The compact regions are nested, nonempty near zero, and converge in
Hausdorff distance to the zero-rank subdifferential. -/
theorem convex_regions_compact_tendsto_of_nonempty {D : Set E} {u : E → ℝ}
    (hD : IsOpen D) (hc : ConvexOn ℝ D u) (h0 : (0 : E) ∈ D)
    (hne : (slopes D u 0).Nonempty) :
    ∃ R > 0,
      (∀ a ∈ Icc 0 R, IsCompact (slopeRegion (slopes D u) a) ∧
        (slopeRegion (slopes D u) a).Nonempty) ∧
      Monotone (slopeRegion (slopes D u)) ∧
      Filter.Tendsto (fun a : ℝ => hausdorffDist (slopeRegion (slopes D u) a)
        (slopes D u 0)) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  obtain ⟨r, hr, hball⟩ := isOpen_iff.mp hD 0 h0
  have hclosed : closedBall (0 : E) (r / 2) ⊆ D :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hu : ContinuousOn u (closedBall (0 : E) (r / 2)) :=
    (ConvexOn.continuousOn hD hc).mono hclosed
  obtain ⟨hcompact, hlimit⟩ :=
    slopes_regions_compact_tendsto (half_pos hr) hclosed hu hne
  exact ⟨r / 2 / 2, half_pos (half_pos hr), hcompact,
    fun _ _ hab => slopeRegion_mono _ hab, hlimit⟩

/-- Compactness and Hausdorff convergence from precisely finite convexity on an
open neighborhood, with no separate continuity or existence assumptions. -/
theorem convex_regions_compact_tendsto {D : Set E} {u : E → ℝ}
    (hD : IsOpen D) (hc : ConvexOn ℝ D u) (h0 : (0 : E) ∈ D) :
    ∃ R > 0,
      (∀ a ∈ Icc 0 R, IsCompact (slopeRegion (slopes D u) a) ∧
        (slopeRegion (slopes D u) a).Nonempty) ∧
      Monotone (slopeRegion (slopes D u)) ∧
      Filter.Tendsto (fun a : ℝ => hausdorffDist (slopeRegion (slopes D u) a)
        (slopes D u 0)) (𝓝[Set.Ici 0] 0) (𝓝 0) :=
  convex_regions_compact_tendsto_of_nonempty hD hc h0 (slopes_nonempty hD hc h0)

/-- Compactness holds for every closed rank ball strictly inside the region
where the potential is continuous. -/
theorem isCompact_slopeRegion_of_lt {D : Set E} {u : E → ℝ} {a R : ℝ}
    (ha : a < R) (hD : closedBall (0 : E) R ⊆ D)
    (hu : ContinuousOn u (closedBall (0 : E) R)) :
    IsCompact (slopeRegion (slopes D u) a) := by
  obtain ⟨B, hB, hbound⟩ :=
    ((isCompact_closedBall (0 : E) R).image_of_continuousOn hu).isBounded.exists_pos_norm_le
  have habs : ∀ z ∈ closedBall (0 : E) R, |u z| ≤ B := by
    intro z hz
    simpa only [Real.norm_eq_abs] using hbound (u z) ⟨z, hz, rfl⟩
  let S := restrictedSlopes (closedBall (0 : E) a) D u
  have hclosed : IsClosed {p : E × E | p.2 ∈ S p.1} :=
    isClosed_restrictedSlopes_graph isClosed_closedBall
      (hu.mono (closedBall_subset_closedBall ha.le))
  have hbounded : ∀ x, ‖x‖ ≤ a → ∀ y ∈ S x, ‖y‖ ≤ (2 * B) / (R - a) := by
    intro x hx y hy
    have hsub : closedBall x (R - a) ⊆ closedBall (0 : E) R := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm, sub_zero]
      have hzx : ‖z - x‖ ≤ R - a := by simpa [dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
        simpa using norm_add_le (z - x) x
      linarith
    have hxR : x ∈ closedBall (0 : E) R := by
      simpa using hx.trans ha.le
    apply slope_norm_le_osc_div (sub_pos.mpr ha) (by positivity) (hsub.trans hD) _ hy.2
    intro z hz
    have hzB := habs z (hsub hz)
    have hxB := habs x hxR
    linarith [le_abs_self (u z), neg_abs_le (u x)]
  rw [← slopeRegion_restricted (D := D) (u := u)
    (show closedBall (0 : E) a ⊆ closedBall 0 a from Subset.rfl)]
  exact isCompact_slopeRegion S hclosed hbounded le_rfl

/-- Compactness of every C_a in the unit-ball normalization of Lemma regions. -/
theorem unitBall_slopeRegion_compact {u : E → ℝ}
    (hc : ConvexOn ℝ (ball (0 : E) 1) u) {a : ℝ} (ha : a < 1) :
    IsCompact (slopeRegion (slopes (ball (0 : E) 1) u) a) := by
  have hmid : a < (a + 1) / 2 := by linarith
  have hsub : closedBall (0 : E) ((a + 1) / 2) ⊆ ball 0 1 :=
    closedBall_subset_ball (by linarith)
  exact isCompact_slopeRegion_of_lt hmid hsub
    ((ConvexOn.continuousOn isOpen_ball hc).mono hsub)

/-- The complete compact-set assertion at the start of Lemma regions.
The subsequent probability identity is a separate statement. -/
theorem unitBall_regions {u : E → ℝ}
    (hc : ConvexOn ℝ (ball (0 : E) 1) u) :
    (∀ a ∈ Ico 0 1, IsCompact (slopeRegion (slopes (ball (0 : E) 1) u) a) ∧
      (slopeRegion (slopes (ball (0 : E) 1) u) a).Nonempty) ∧
    Monotone (slopeRegion (slopes (ball (0 : E) 1) u)) ∧
    Filter.Tendsto (fun a : ℝ => hausdorffDist
      (slopeRegion (slopes (ball (0 : E) 1) u) a) (slopes (ball (0 : E) 1) u 0))
      (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  have h0 : (0 : E) ∈ ball (0 : E) 1 := by simp
  obtain ⟨R, hR, _, hmono, hlimit⟩ :=
    convex_regions_compact_tendsto isOpen_ball hc h0
  refine ⟨?_, hmono, hlimit⟩
  intro a ha
  exact ⟨unitBall_slopeRegion_compact hc ha.2,
    (slopes_nonempty isOpen_ball hc h0).mono (zeroValue_subset_slopeRegion _ ha.1)⟩

/-- The decreasing intersection of all positive-radius compact regions equals
the zero-rank subdifferential. -/
theorem unitBall_regions_inter {u : E → ℝ}
    (hc : ConvexOn ℝ (ball (0 : E) 1) u) :
    (⋂ a ∈ Ioo (0 : ℝ) 1, slopeRegion (slopes (ball (0 : E) 1) u) a) =
      slopes (ball (0 : E) 1) u 0 := by
  let S := slopes (ball (0 : E) 1) u
  obtain ⟨hcompact, _, hlimit⟩ := unitBall_regions hc
  have h0 := hcompact 0 (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
  rw [slopeRegion_zero] at h0
  ext y
  constructor
  · intro hy
    have hyall : ∀ a ∈ Ioo (0 : ℝ) 1, y ∈ slopeRegion S a := by
      simpa only [mem_iInter] using hy
    apply h0.1.isClosed.mem_iff_infDist_zero h0.2 |>.2
    apply le_antisymm _ infDist_nonneg
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlimit ε hε
    let a := min (δ / 2) (1 / 2)
    have ha0 : 0 < a := lt_min (half_pos hδ) (by norm_num)
    have ha1 : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have haδ : a < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hd' := hd (show a ∈ Ici (0 : ℝ) from ha0.le)
      (show dist a 0 < δ by simpa [Real.dist_eq, abs_of_pos ha0] using haδ)
    have hca := hcompact a ⟨ha0.le, ha1⟩
    have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hca.2 h0.2
      hca.1.isBounded h0.1.isBounded
    have hi := infDist_le_hausdorffDist_of_mem (hyall a ⟨ha0, ha1⟩) hfin
    have he : hausdorffDist (slopeRegion S a) (S 0) < ε := by
      simpa [S, Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hd'
    simpa using hi.trans he.le
  · intro hy
    simp only [mem_iInter]
    intro a ha
    exact zeroValue_subset_slopeRegion _ ha.1.le hy

end P21481
