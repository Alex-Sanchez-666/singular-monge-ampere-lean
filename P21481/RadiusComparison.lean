import P21481.ConvexSupport

open MeasureTheory Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Q : E → E} {u : E → ℝ}
  {X : Set E} {p : E → ℝ}

theorem convex_comparison_radius (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hQ : Measurable Q) (hsel : ∀ᵐ x ∂rankLaw μ, Q x ∈ slopes (ball 0 1) u x)
    (hlaw : (rankLaw μ).map Q = μ.withDensity (fun x => ENNReal.ofReal (p x)))
    (hX : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map Q, y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) :
    ∀ r : ℝ, 0 < r → r < 1 → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ A ⊆ ball (0:E) r, MeasurableSet A →
        ENNReal.ofReal c * singularRadialMeasure μ A ≤ μ (slopeImage (ball 0 1) u A) ∧
        μ (slopeImage (ball 0 1) u A) ≤ ENNReal.ofReal C * singularRadialMeasure μ A := by
  have hac : (rankLaw μ).map Q ≪ μ := by
    rw [hlaw]
    exact withDensity_absolutelyContinuous _ _
  have hd := dense_slopes_of_law hQ hsel hfull
  intro r _ hr1
  obtain ⟨M,hM,hbound⟩ := (unitBall_slopeRegion_compact hc hr1).isBounded.exists_pos_norm_le
  obtain ⟨c,C,hc0,hcC,hp⟩ := hb (M+1) (by positivity)
  have hC := hc0.trans_le hcC
  let O := closure X ∩ ball (0:E) (M+1)
  have hden : ∀ A, MeasurableSet A → A ⊆ O →
      ENNReal.ofReal c * μ A ≤ (rankLaw μ).map Q A ∧
      (rankLaw μ).map Q A ≤ ENNReal.ofReal C * μ A := by
    intro A hA hsub
    have hn : ∀ᵐ y ∂μ, y ∉ frontier X := by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using hX.addHaar_frontier μ
    have bounds : ∀ᵐ y ∂μ.restrict A, c ≤ p y ∧ p y ≤ C := by
      filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hn, ae_restrict_of_ae hp]
        with y hy hy' hpy
      have he : y ∈ interior X := by
        by_contra h
        exact hy' ⟨(hsub hy).1,h⟩
      exact hpy ⟨interior_subset he,(hsub hy).2⟩
    rw [hlaw, withDensity_apply _ hA, ← setLIntegral_const, ← setLIntegral_const]
    exact ⟨lintegral_mono_ae (bounds.mono fun _ h => ENNReal.ofReal_le_ofReal h.1),
      lintegral_mono_ae (bounds.mono fun _ h => ENNReal.ofReal_le_ofReal h.2)⟩
  refine ⟨C⁻¹,c⁻¹,inv_pos.mpr hC,(by simpa using one_div_le_one_div_of_le hc0 hcC),
    ?_⟩
  intro A hsub hA
  have hin : slopeImage (ball 0 1) u A ⊆ O := by
    rintro y ⟨x,hx,hy⟩
    have hx' : ‖x‖ < r := by simpa using hsub hx
    refine ⟨slopes_in_closure hc hd hX (ball_subset_ball hr1.le (hsub hx)) hy,?_⟩
    rw [mem_ball,dist_zero_right]
    exact (hbound y ⟨x,hx'.le,hy⟩).trans_lt (lt_add_one M)
  obtain ⟨lo,hi⟩ := local_measure_comparison_all_sets
    (isClosed_closure.measurableSet.inter measurableSet_ball) hden hin
  rw [transport_inverse hc hQ hac hsel hA (hsub.trans (ball_subset_ball hr1.le))] at lo hi
  constructor
  · refine (mul_le_mul_of_nonneg_left hi (show 0 ≤ ENNReal.ofReal C⁻¹ from bot_le)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hC.ne',
      ENNReal.ofReal_one,one_mul]
  · have h := mul_le_mul_of_nonneg_left lo (show 0 ≤ ENNReal.ofReal c⁻¹ from bot_le)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc0.ne',
      ENNReal.ofReal_one,one_mul] at h

end P21481
