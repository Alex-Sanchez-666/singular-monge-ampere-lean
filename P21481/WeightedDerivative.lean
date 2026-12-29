import P21481.WeightedRadial
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {w : E} {W : Set E} {k : E → B}

variable [FiniteDimensional ℝ E]

theorem weightedRadial_deriv (n : ℕ) (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hw : w ∈ W) (hk : ContDiffOn ℝ ∞ k W) :
    HasFDerivAt (weightedRadial n k) (weightedRadial (n+1) (fderiv ℝ k) w) w := by
  obtain ⟨hd,hd'⟩ := (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hk
  obtain ⟨S,hs,hsw,M,hM⟩ := weighted_local_bound (n+1) ho hc h0 hw hd'.continuousOn
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun z t => t^n • k (t • z))
    (F':=fun z t => t^(n+1) • fderiv ℝ k (t • z)) (bound:=fun _ => M)
    hs ((ho.eventually_mem hw).mono fun z hz =>
      (weighted_integrable n hc h0 hz hk.continuousOn).aestronglyMeasurable_restrict_uIoc)
    (weighted_integrable n hc h0 hw hk.continuousOn)
    (weighted_integrable (n+1) hc h0 hw hd'.continuousOn).aestronglyMeasurable_restrict_uIoc
    (Eventually.of_forall fun t ht => hM t (uIoc_subset_uIcc ht))
    intervalIntegrable_const
    (Eventually.of_forall fun t ht z hz => weighted_deriv n t
      (hd.differentiableAt (ho.mem_nhds (segment_mem_domain hc h0 (hsw hz) (uIoc_subset_uIcc ht)))))
end P21481
