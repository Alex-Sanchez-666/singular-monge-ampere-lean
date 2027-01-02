import P21481.SchauderNormalized
import P21481.SchauderScaledIntegral
import P21481.SchauderShiftDelta
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {a K c r : ℝ} {B : E →L[ℝ] E}

theorem schDilation_delta {C : E →L[ℝ] E} {δ T : ℝ}
    (ha : 0 < a) (hk : 0 < K) (hd : 0 ≤ δ) (ht : 0 ≤ T)
    (hlip : ∀ u v : ℝ, |schCut u-schCut v| ≤ T * |u-v|)
    (hb : ∀ v, ‖B v‖ ≤ ‖v‖ / a)
    (he : ∀ v, ‖B v - C v‖ ≤ δ * ‖v‖)
    (hB : ∀ v, ‖v‖ ^ 2 ≤ schQuad (K^2/a) B v)
    (hC : ∀ v, ‖v‖ ^ 2 ≤ schQuad (K^2/a) C v)
    (hu : ∀ v, ⟪B v,v⟫ ≤ ‖v‖ ^ 2 / a)
    (hv : ∀ v, ⟪C v,v⟫ ≤ ‖v‖ ^ 2 / a)
    {z p : E} (hr : 0 < r) (hz : ‖z-p‖ ≤ r/2) :
    μ.real (ball (0:E) (a/(2*K))) *
      (∫ w, |schDilation μ (schProfile (K^2/a) B) z r w -
        schDilation μ (schProfile (K^2/a) C) p r w| ∂μ) ≤
      2 * (μ.real (closedBall (0:E) 2) * (T * (K^2/a * (6/a * (‖z-p‖/r) + 9*δ)))) := by
  let F := schProfile (K^2/a) B
  let G := schProfile (K^2/a) C
  let A := r ^ Module.finrank ℝ E * ∫ v, F v ∂μ
  let D := r ^ Module.finrank ℝ E * ∫ v, G v ∂μ
  obtain ⟨hp,hm⟩ := schProfile_mass μ ha hk hB hu
  obtain ⟨hp',hm'⟩ := schProfile_mass μ ha hk hC hv
  have hr' := pow_pos hr (Module.finrank ℝ E)
  have hA : 0 < A := mul_pos hr' (hp.trans_le hm)
  have hD : 0 < D := mul_pos hr' (hp'.trans_le hm')
  obtain ⟨hf,hf',_,_,_⟩ := schDilation_local μ ha hk hB hu hr (x:=z)
    (H:=fun _ => 0) continuousOn_const
  obtain ⟨hg,hg',hn,_,_⟩ := schDilation_local μ ha hk hC hv hr (x:=p)
    (H:=fun _ => 0) continuousOn_const
  have h := schNormalized_L1 μ (D:=D) hA hf hg hn hf' hg'
  let R := fun w => |F (r⁻¹ • (w-z)) - G (r⁻¹ • (w-p))|
  have hR : Continuous R := by
    have h₁ : Continuous F := (schProfile_smooth _ _).continuous
    have h₂ : Continuous G := (schProfile_smooth _ _).continuous
    unfold R
    fun_prop
  have hs := schShift_delta ha (by positivity) hd ht hlip hb he hB hC hr hz
  have hi := schScaled_integral μ hR p hr (fun v => (hs v).1) (fun v => (hs v).2)
  have heq : (fun w => |A * schDilation μ F z r w - D * schDilation μ G p r w|) = R := by
    funext w
    change |A * (F (r⁻¹ • (w-z)) / A) - D * (G (r⁻¹ • (w-p)) / D)| = R w
    rw [mul_div_cancel₀ _ hA.ne',mul_div_cancel₀ _ hD.ne']
  rw [heq] at h
  apply le_of_mul_le_mul_left _ hr'
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hr'.le)
    (integral_nonneg fun _ => abs_nonneg _)).trans (h.trans ?_)
  exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end P21481
