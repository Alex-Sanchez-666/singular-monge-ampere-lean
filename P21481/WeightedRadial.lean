import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {w : E} {W : Set E} {k : E → B}

noncomputable def weightedRadial (n : ℕ) (k : E → B) (w : E) :=
  ∫ r : ℝ in 0..1, r^n • k (r • w)

theorem segment_mem_domain (hc : Convex ℝ W) (h0 : 0 ∈ W) (hw : w ∈ W)
    {t : ℝ} (ht : t ∈ uIcc (0:ℝ) 1) : t • w ∈ W := by
  rw [uIcc_of_le zero_le_one] at ht
  simpa using hc hw h0 ht.1 (sub_nonneg.mpr ht.2) (by ring : t+(1-t)=1)

theorem weighted_integrable (n : ℕ) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hw : w ∈ W) (hk : ContinuousOn k W) :
    IntervalIntegrable (fun t : ℝ => t^n • k (t • w)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  exact (continuousOn_id.pow _).smul (hk.comp
    (show Continuous (fun t : ℝ => t • w) by fun_prop).continuousOn
    (fun _ ht => segment_mem_domain hc h0 hw ht))

theorem weighted_deriv (n : ℕ) (t : ℝ) (hk : DifferentiableAt ℝ k (t • w)) :
    HasFDerivAt (fun z => t^n • k (t • z)) (t^(n+1) • fderiv ℝ k (t • w)) w := by
  have h := (hasFDerivAt_id (𝕜:=ℝ) w).const_smul t
  apply ((hk.hasFDerivAt.comp w h).const_smul (t^n)).congr_fderiv
  ext1 z
  simp [pow_succ,smul_smul]

variable [FiniteDimensional ℝ E]
theorem weighted_local_bound (n : ℕ) (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hw : w ∈ W) (hk : ContinuousOn k W) :
    ∃ S ∈ 𝓝 w, S ⊆ W ∧ ∃ M : ℝ, ∀ t ∈ uIcc (0:ℝ) 1, ∀ z ∈ S, ‖t^n • k (t • z)‖ ≤ M := by
  obtain ⟨r,hr,hrw⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hw)
  let S := closedBall w r ×ˢ uIcc (0:ℝ) 1
  have hcont : ContinuousOn (fun p : E × ℝ => ‖p.2^n • k (p.2 • p.1)‖) S :=
    ((continuous_snd.continuousOn.pow n).smul
      (hk.comp (continuous_snd.smul continuous_fst).continuousOn
        (fun _ h => segment_mem_domain hc h0 (hrw h.1) h.2))).norm
  obtain ⟨M,hM⟩ := ((isCompact_closedBall w r).prod isCompact_uIcc).bddAbove_image hcont
  exact ⟨_,closedBall_mem_nhds _ hr,hrw,M,fun t ht z hz => hM ⟨(z,t),⟨hz,ht⟩,rfl⟩⟩
end P21481
