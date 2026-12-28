import P21481.Packing
open MeasureTheory Metric Set
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- A slab in a ball is contained in the exit layer of a half-ball cut at t.
This also works for t larger than the ball radius. -/
theorem slab_haar (μ : Measure E) [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {S : Set E}
    (hs : ∀ x ∈ S, ‖x‖ ≤ 2*r ∧ |⟪e,x⟫| ≤ t) :
    μ.real S ≤ (5 ^ Module.finrank ℝ E * μ.real (ball (0:E) 1)) * t *
      r ^ (Module.finrank ℝ E - 1) := by
  let K := closedBall (0:E) (2*r) ∩ {x | ⟪e,x⟫ ≤ t}
  have hc : Convex ℝ K := (convex_closedBall (0:E) (2*r)).inter
    (convex_halfSpace_le (innerSL ℝ e).isLinear t)
  have hm : MeasurableSet K := measurableSet_closedBall.inter
    (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hb : K ⊆ closedBall (0:E) (2*r) := inter_subset_left
  let v := (3*t) • e
  have hv : ‖v‖ ≤ 3*t := by
    simp [v,norm_smul,he,Real.norm_of_nonneg (show 0 ≤ 3*t by positivity)]
  have hsub : S ⊆ exitLayer K v := by
    intro x hx
    obtain ⟨h1,h2⟩ := hs x hx
    refine ⟨⟨by simpa using h1, (abs_le.mp h2).2⟩, ?_⟩
    intro h
    have h3 : ⟪e,x + (3*t) • e⟫ ≤ t := h.2
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he] at h3
    linarith [(abs_le.mp h2).1]
  have hf : μ (exitLayer K v) ≠ ⊤ :=
    ((measure_mono (show exitLayer K v ⊆ closedBall (0:E) (2*r) from
      fun _ hx => hb hx.1)).trans_lt measure_closedBall_lt_top).ne
  have h := (mul_le_mul_of_nonneg_left (measureReal_mono hsub hf) hr.le).trans
    (exit_volume_scaled μ hc hm hb ht hr (by norm_num) hv)
  rw [show 2*r+3*r=5*r by ring, μ.addHaar_real_closedBall 0 (by positivity), mul_pow] at h
  have hp : r ^ Module.finrank ℝ E = r ^ (Module.finrank ℝ E - 1) * r := by
    rw [← pow_succ, Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E))]
  rw [hp] at h
  apply (mul_le_mul_iff_right₀ hr).mp
  exact h.trans (by ring_nf; exact le_rfl)
end P21481
