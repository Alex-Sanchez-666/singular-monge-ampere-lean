import P21481.Local
import P21481.Regions

namespace P21481
open Set Metric
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Slopes with rank restricted to a closed set inside the domain. -/
def restrictedSlopes (K D : Set E) (u : E → ℝ) (x : E) : Set E :=
  {y | x ∈ K ∧ y ∈ slopes D u x}

/-- Continuity on the rank set suffices for the closed subgradient graph. -/
theorem isClosed_restrictedSlopes_graph {K D : Set E} {u : E → ℝ}
    (hK : IsClosed K) (hu : ContinuousOn u K) :
    IsClosed {p : E × E | p.2 ∈ restrictedSlopes K D u p.1} := by
  have hK' : IsClosed {p : E × E | p.1 ∈ K} := hK.preimage continuous_fst
  have hu' : ContinuousOn (fun p : E × E => u p.1) {p | p.1 ∈ K} :=
    hu.comp continuous_fst.continuousOn (fun _ h => h)
  have hc (z : E) : IsClosed {p : E × E | p.1 ∈ K ∧
      u p.1 + ⟪p.2, z - p.1⟫ ≤ u z} :=
    hK'.isClosed_le
      (hu'.add (continuous_snd.inner (continuous_const.sub continuous_fst)).continuousOn)
      continuous_const.continuousOn
  convert hK'.inter (isClosed_biInter fun z (_ : z ∈ D) => hc z) using 1
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, restrictedSlopes, slopes]
  aesop

theorem slopeRegion_restricted {K D : Set E} {u : E → ℝ} {a : ℝ}
    (hK : closedBall (0 : E) a ⊆ K) :
    slopeRegion (restrictedSlopes K D u) a = slopeRegion (slopes D u) a := by
  ext y
  constructor
  · rintro ⟨x, hx, _, hy⟩
    exact ⟨x, hx, hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, hK (by simpa using hx), hy⟩

/-- Testing a supporting slope in its own direction bounds its norm. -/
theorem slope_norm_le_osc_div {D : Set E} {u : E → ℝ} {x y : E} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hD : closedBall x r ⊆ D)
    (hosc : ∀ z ∈ closedBall x r, u z - u x ≤ M)
    (hy : y ∈ slopes D u x) : ‖y‖ ≤ M / r := by
  by_cases hy0 : y = 0
  · simp only [hy0, norm_zero]
    exact div_nonneg hM hr.le
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let z := x + (r / ‖y‖) • y
  have hz : z ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm]
    simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hn)]
    exact le_of_eq (div_mul_cancel₀ r hn.ne')
  have hi : ⟪y, z - x⟫ = r * ‖y‖ := by
    simp only [z, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hs := hy z (hD hz)
  have ho := hosc z hz
  rw [hi] at hs
  apply (le_div_iff₀ hr).2
  nlinarith

/-- Uniform two-sided bounds on the potential give locally bounded slopes. -/
theorem slope_norm_le_of_abs_le {D : Set E} {u : E → ℝ} {x y : E} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hD : closedBall (0 : E) R ⊆ D)
    (hu : ∀ z ∈ closedBall (0 : E) R, |u z| ≤ B)
    (hx : ‖x‖ ≤ R / 2) (hy : y ∈ slopes D u x) :
    ‖y‖ ≤ 4 * B / R := by
  have hsub : closedBall x (R / 2) ⊆ closedBall (0 : E) R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, sub_zero]
    have hzx : ‖z - x‖ ≤ R / 2 := by simpa [dist_eq_norm] using hz
    have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
      simpa using norm_add_le (z - x) x
    linarith
  have hxR : x ∈ closedBall (0 : E) R := by
    simp only [mem_closedBall, dist_eq_norm, sub_zero]
    linarith
  have hb := slope_norm_le_osc_div (half_pos hR) (show 0 ≤ 2 * B by positivity)
    (hsub.trans hD) (fun z hz => ?_) hy
  · convert hb using 1
    ring
  · have hzB := hu z (hsub hz)
    have hxB := hu x hxR
    exact sub_le_iff_le_add.mpr (by linarith [le_abs_self (u z), neg_abs_le (u x)])

variable [ProperSpace E]

/-- Closed slope images of small balls are compact and converge to the zero fiber.
Nonemptiness of the zero fiber ensures that this is Hausdorff convergence of
nonempty compact sets. -/
theorem slopes_regions_compact_tendsto {D : Set E} {u : E → ℝ} {R : ℝ}
    (hR : 0 < R) (hD : closedBall (0 : E) R ⊆ D)
    (hu : ContinuousOn u (closedBall (0 : E) R))
    (hne : (slopes D u 0).Nonempty) :
    (∀ a ∈ Icc 0 (R / 2), IsCompact (slopeRegion (slopes D u) a) ∧
      (slopeRegion (slopes D u) a).Nonempty) ∧
    Filter.Tendsto (fun a : ℝ => hausdorffDist (slopeRegion (slopes D u) a)
      (slopes D u 0)) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ :=
    ((isCompact_closedBall (0 : E) R).image_of_continuousOn hu).isBounded.exists_pos_norm_le
  have habs : ∀ z ∈ closedBall (0 : E) R, |u z| ≤ B := by
    intro z hz
    simpa only [Real.norm_eq_abs] using hbound (u z) ⟨z, hz, rfl⟩
  let S := restrictedSlopes (closedBall (0 : E) (R / 2)) D u
  have hclosed : IsClosed {p : E × E | p.2 ∈ S p.1} :=
    isClosed_restrictedSlopes_graph isClosed_closedBall
      (hu.mono (closedBall_subset_closedBall (by linarith)))
  have hbounded : ∀ x, ‖x‖ ≤ R / 2 → ∀ y ∈ S x, ‖y‖ ≤ 4 * B / R := by
    intro x hx y hy
    exact slope_norm_le_of_abs_le hR hB.le hD habs hx hy.2
  have heq (a : ℝ) (ha : a ≤ R / 2) :
      slopeRegion S a = slopeRegion (slopes D u) a :=
    slopeRegion_restricted (closedBall_subset_closedBall ha)
  have hzero : S 0 = slopes D u 0 := by
    ext y
    simp [S, restrictedSlopes, le_of_lt (half_pos hR)]
  constructor
  · intro a ha
    refine ⟨?_, hne.mono (zeroValue_subset_slopeRegion _ ha.1)⟩
    rw [← heq a ha.2]
    exact isCompact_slopeRegion S hclosed hbounded ha.2
  · have ht := tendsto_hausdorffDist_slopeRegion S (half_pos hR) hclosed hbounded
    have hevent : (fun a : ℝ => hausdorffDist (slopeRegion S a) (S 0)) =ᶠ[𝓝 0]
        (fun a => hausdorffDist (slopeRegion (slopes D u) a) (slopes D u 0)) := by
      apply Metric.eventually_nhds_iff.mpr
      refine ⟨R / 2, half_pos hR, ?_⟩
      intro a ha
      have ha' : a ≤ R / 2 := by
        have := le_abs_self a
        simp only [Real.dist_eq, sub_zero] at ha
        linarith
      dsimp only
      rw [heq a ha', hzero]
    exact ht.congr' (hevent.filter_mono nhdsWithin_le_nhds)

end P21481
