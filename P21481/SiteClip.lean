import P21481.SiteEnvelope
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → E) (w : ι → ℝ)

/-- Keep the highest plane at height zero and raise any plane too low to
affect the envelope on the source ball. -/
theorem site_clip :
    ∃ (v : ι → ℝ) (c : ℝ), v ∈ Icc (fun _ => -2 * ‖p‖) (fun _ => 0) ∧
      (∀ i, w i - c ≤ v i) ∧
      ∀ x ∈ ball (0:E) 1, siteEnvelope p v x = siteEnvelope p w x - c := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  let v (i : ι) := max (w i - w j) (-2 * ‖p‖)
  have hv (i : ι) : w i - w j ≤ v i := le_max_left _ _
  refine ⟨v,w j,⟨fun i => le_max_right _ _,fun i => max_le
    (sub_nonpos.mpr (hj i (Finset.mem_univ i))) (by nlinarith [norm_nonneg p])⟩,hv,?_⟩
  intro x hx
  have h (i : ι) : |⟪p i,x⟫| ≤ ‖p‖ := by
    apply (abs_real_inner_le_norm _ _).trans
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp hx).le).trans
      (norm_le_pi_norm p i)
  obtain ⟨i,hi⟩ := site_active p v x
  obtain ⟨k,hk⟩ := site_active p w x
  apply le_antisymm
  · rw [hi]
    unfold v
    rcases max_choice (w i - w j) (-2 * ‖p‖) with e|e
    · rw [e]
      linarith [site_le_envelope p w x i]
    rw [e]
    linarith [(abs_le.mp (h i)).2,(abs_le.mp (h j)).1,site_le_envelope p w x j]
  · linarith [hv k,site_le_envelope p v x k]

end P21481
