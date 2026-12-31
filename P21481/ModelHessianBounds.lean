import P21481.ModelHessianSmooth
open Set Metric Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem model_hessian_bounds (d : ℕ) (ω : ℝ) :
    let H := fderiv ℝ (gradient (modelRadial (E := E) d ω))
    ∃ R > (0:ℝ), ∃ M > (0:ℝ),
      ∀ x : E, ‖x‖ ∈ Icc (1/2:ℝ) 2 → ‖H x‖ ≤ R ∧
        ∀ y : E, ‖y‖ ∈ Icc (1/2:ℝ) 2 → ‖H x - H y‖ ≤ M * ‖x-y‖ := by
  intro H
  let S := {x : E | ‖x‖ ∈ Icc (1/2:ℝ) 2}
  have hs : IsCompact S := (isCompact_closedBall (0:E) 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)
  have hd (x : E) (hx : x ∈ S) : ContDiffAt ℝ 1 H x := by
    have hp : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx.1
    exact model_hessian_smooth (norm_pos_iff.mp hp) d ω
  have hl : LocallyLipschitzOn S H := by
    intro x hx
    obtain ⟨K,t,ht,hK⟩ := (hd x hx).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hK⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hs
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn
    (show ContinuousOn H S from fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),L+1,by positivity,?_⟩
  intro x hx
  refine ⟨(hB x hx).trans (le_max_left _ _),?_⟩
  intro y hy
  have h := hL.dist_le_mul _ hx _ hy
  rw [dist_eq_norm,dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end P21481
