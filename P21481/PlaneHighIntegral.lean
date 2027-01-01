import P21481.PlaneHighScale
import P21481.PlaneHighBudget
import P21481.PlaneHighSlice
import P21481.PlaneHighCost
import P21481.PlaneNearJoint
open MeasureTheory Set
namespace P21481

theorem plane_high_integral {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) {c K : ℝ} (hc : 0 < c) (hk : 0 < K)
    (ht : ∀ L p v : ℝ, 1 ≤ L → Real.sqrt (4*c*|v|) ≤ L →
      |T p v| ≤ K*(L+|p|)^((9:ℝ)/8)) :
    ∃ D > (0:ℝ), ∀ P : ℝ, 1 ≤ P →
      let μ := (volume.restrict (Ioi (planeSplitHeight P))).prod (volume : Measure ℝ)
      let f := fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2 *
        (planeNearFlux T z.1 z.2 - T z.2 0/z.1)
      Integrable f μ ∧ (∫ z, |f z| ∂μ) ≤ D := by
  let M := 19488*K^((3:ℝ)/2)*(1+Real.sqrt (4*c))^((11:ℝ)/16)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨24*M,by positivity,?_⟩
  intro P hp μ f
  have hp' := zero_lt_one.trans_le hp
  have hh := (plane_high_scale hc hp (le_refl (planeSplitHeight P))).1
  have hh' := zero_lt_one.trans_le hh
  have hq : Continuous (fun z : ℝ × ℝ => T z.2 0) :=
    h.continuous.comp (continuous_snd.prodMk continuous_const)
  have hmeas : AEStronglyMeasurable f μ := by
    have hcont : ContinuousOn f (Ioi (planeSplitHeight P) ×ˢ (univ : Set ℝ)) := by
      intro z hz
      have hy : 0 < z.1 := hh'.trans hz.1
      exact ((plane_phi_joint1 hc hy hp' z.2).mul ((plane_near_joint h z.1 hy z.2).sub
        (hq.continuousAt.div continuousAt_fst hy.ne'))).continuousWithinAt
    unfold μ
    nth_rw 2 [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  apply plane_high_budget hh hmeas _ hm
  intro y hy
  have hy' := hh'.trans hy
  obtain ⟨hi,he⟩ := plane_high_slice h hc hk ht hp hy'
  exact ⟨hi,he.trans (plane_high_cost (hp'.trans_le (le_max_left _ _)) hk
    (by positivity) hy' (plane_high_scale hc hp (le_of_lt hy)).2)⟩
end P21481
