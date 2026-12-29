import P21481.RecordHeight
import P21481.DiameterContinuity
open Set Metric Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Set E} {u : E → ℝ}

theorem critical_heights (hn : ∀ z ∈ D, 0 ≤ u z)
    (hk : ∀ t : ℝ, 0 < t → IsCompact (sectionAt D u t)) {T : ℝ} {d : ℕ}
    (hu : ∀ M : ℝ, ∃ t ∈ Ioc 0 T, M*t < diam (sectionAt D u t)^(d+1)) :
    let F := fun t => diam (sectionAt D u t)
    ∃ t : ℕ → ℝ, StrictAnti t ∧ (∀ n, t n ∈ Ioc 0 T) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n => t n / F (t n) ^ (d+1)) atTop (𝓝 0) ∧
      ∀ n, ∀ v ∈ Icc 1 (T/t n), F (v*t n) ≤ v^(1/((d+1:ℕ):ℝ))*F (t n) := by
  intro F
  let f := fun s => F s ^ (d+1) / s
  have hc : ContinuousOn f (Ioc 0 T) :=
    (((section_diam_continuous hn hk).mono Ioc_subset_Ioi_self).pow _).div
      continuousOn_id (fun _ hs => ne_of_gt hs.1)
  obtain ⟨t,ha,ht,hz,hg,hm⟩ := record_heights hc (by
    intro M
    obtain ⟨s,hs,h⟩ := hu M
    exact ⟨s,hs,(lt_div_iff₀ hs.1).mpr h⟩)
  refine ⟨t,ha,ht,hz,?_,?_⟩
  · simpa only [f,Pi.inv_def,inv_div] using hg.inv_tendsto_atTop
  intro n v hv
  have ht0 := (ht n).1
  have hv0 := zero_lt_one.trans_le hv.1
  have h := hm n (v*t n)
    ⟨le_mul_of_one_le_left ht0.le hv.1,(le_div_iff₀ ht0).mp hv.2⟩
  unfold f at h
  have h' := (div_le_div_iff₀ (mul_pos hv0 ht0) ht0).mp h
  have he : F (v*t n) ^ (d+1) ≤ v * F (t n) ^ (d+1) := by
    apply le_of_mul_le_mul_right _ ht0
    linarith
  have hF : 0 ≤ F (t n) := diam_nonneg
  have hp : (0:ℝ) < ((d+1:ℕ):ℝ) := by positivity
  have H := root_bound (Nat.succ_pos d) diam_nonneg he
  rwa [Real.mul_rpow hv0.le (pow_nonneg hF _),← Real.rpow_natCast_mul hF,
    mul_one_div_cancel hp.ne',Real.rpow_one] at H
end P21481
