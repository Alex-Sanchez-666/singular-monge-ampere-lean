import P21481.SchauderDilationDelta
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {a K N : ℝ}

/-- The two-center estimate in SchauderKernel, uniform in the field and its
choice of frozen inverses. -/
theorem schKernel_pair (ha : 0 < a) (hk : 0 < K) (hn : 0 < N) :
    ∃ D : ℝ, 0 < D ∧ ∀ (L : E → (E →L[ℝ] E) →L[ℝ] ℝ) (B : E → E →L[ℝ] E),
      (∀ x ∈ ball (0:E) 1, ∀ y ∈ ball (0:E) 1, ‖L x-L y‖ ≤ N * Real.sqrt ‖x-y‖) →
      (∀ x ∈ ball (0:E) 1, (∀ v, schMatrix (L x) (B x v) = v) ∧
        (∀ v, B x (schMatrix (L x) v) = v) ∧ (∀ v, ‖B x v‖ ≤ ‖v‖ / a) ∧
        (∀ v, ‖v‖ ^ 2 ≤ schQuad (K^2/a) (B x) v) ∧
        (∀ v, ⟪B x v,v⟫ ≤ ‖v‖ ^ 2 / a)) →
      ∀ p ∈ ball (0:E) (1/2), ∀ z : E, ∀ r : ℝ, 0 < r → r ≤ 1/8 →
        ‖z-p‖ ≤ r/2 →
        (∫ w, |schDilation μ (schProfile (K^2/a) (B z)) z r w -
          schDilation μ (schProfile (K^2/a) (B p)) p r w| ∂μ) ≤
          D * (‖z-p‖/r + Real.sqrt r) := by
  obtain ⟨T,ht,hlip⟩ := schCut_lip
  let V := μ.real (closedBall (0:E) 2)
  let W := μ.real (ball (0:E) (a/(2*K)))
  have hw : 0 < W := ENNReal.toReal_pos (measure_ball_pos μ _ (by positivity)).ne'
    measure_ball_lt_top.ne
  have hv : 0 ≤ V := measureReal_nonneg
  let A := 2 * V * T * (K^2/a)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * (6/a+9*N/a^2) / W + 1,by positivity,?_⟩
  intro L B hl hb p hp z r hr hsmall hz
  rw [mem_ball,dist_zero_right] at hp
  have hp' : p ∈ ball (0:E) 1 := by rw [mem_ball,dist_zero_right]; linarith
  have hz' : z ∈ ball (0:E) 1 := by
    rw [mem_ball,dist_zero_right]; linarith [norm_sub_norm_le z p]
  obtain ⟨hpr,_,hpn,hpl,hpu⟩ := hb p hp'
  obtain ⟨_,hzl,hzn,hzb,hzu⟩ := hb z hz'
  have hd : ‖L p-L z‖ ≤ N * Real.sqrt r := by
    apply (hl p hp' z hz').trans
    rw [norm_sub_rev p z]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hn.le
  have he (v : E) : ‖B z v - B p v‖ ≤ N * Real.sqrt r / a^2 * ‖v‖ := by
    apply (schMetric_change ha hzl hpr hzn hpn v).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
      (sq_nonneg _)
  have h := schDilation_delta μ ha hk (by positivity) ht hlip hzn he hzb hpl hzu hpu hr hz
  apply le_of_mul_le_mul_left _ hw
  apply h.trans
  have hx : 0 ≤ ‖z-p‖/r := by positivity
  have hy := Real.sqrt_nonneg r
  change 2 * (V * _) ≤ _
  calc
    _ = A * (6/a * (‖z-p‖/r) + (9*N/a^2) * Real.sqrt r) := by unfold A; ring
    _ ≤ A * ((6/a+9*N/a^2) * (‖z-p‖/r+Real.sqrt r)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      linarith only [show 0 ≤ 6/a * Real.sqrt r by positivity,
        show 0 ≤ 9*N/a^2 * (‖z-p‖/r) by positivity]
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc W, mul_add W,mul_div_cancel₀ _ hw.ne']
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

end P21481
