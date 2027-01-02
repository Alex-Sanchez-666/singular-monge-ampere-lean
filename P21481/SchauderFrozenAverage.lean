import P21481.SchauderWeighted
import P21481.HessianKernelDerivative
import P21481.LocalHessian
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem schFrozen_average {a K : ℝ} (ha : 0 < a) (hk : 0 < K) :
    ∃ C > (0:ℝ), ∀ B : E →L[ℝ] E, (∀ v, ‖B v‖ ≤ ‖v‖ / a) →
    (∀ v, ‖v‖ ^ 2 ≤ schQuad (K^2/a) B v) → (∀ v, ⟪B v,v⟫ ≤ ‖v‖ ^ 2 / a) →
    ∀ (x : E) (r : ℝ), 0 < r → ∀ (u : E → ℝ) (J : ℝ), 0 ≤ J →
    (∀ w ∈ closedBall x r, ContDiffAt ℝ 2 u w ∧ |u w| ≤ J) →
    r^2 * ‖∫ w, schDilation μ (schProfile (K^2/a) B) x r w •
      fderiv ℝ (gradient u) w ∂μ‖ ≤ C * J := by
  obtain ⟨M,hM,hm⟩ := schProfile_uniform (E:=E) (K^2/a) (1/a)
  let V := μ.real (closedBall (0:E) 1)
  let W := μ.real (ball (0:E) (a/(2*K)))
  have hv : 0 ≤ V := measureReal_nonneg
  have hw : 0 < W := ENNReal.toReal_pos (measure_ball_pos μ _ (by positivity)).ne'
    measure_ball_lt_top.ne
  refine ⟨M*V/W+1,by positivity,?_⟩
  intro B hb hl hu x r hr u J hJ h
  have hB : ‖B‖ ≤ 1/a := by
    apply B.opNorm_le_bound (by positivity)
    intro v
    exact (hb v).trans_eq (by ring)
  obtain ⟨hp,hq⟩ := schProfile_mass μ ha hk hl hu
  apply (schAverage_bound μ hr hJ (schProfile_smooth _ _) (fun _ => schProfile_zero hl)
    (hm B hB) (hp.trans_le hq) h).trans
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_left (mul_nonneg hM.le hv) hw hq).trans
      (le_add_of_nonneg_right zero_le_one)) hJ

/-- The remaining radius derivative estimate for a single frozen operator. -/
def SchauderFrozenDerivative : Prop :=
  ∀ a K N : ℝ, 0 < a → 0 < K → 0 < N → ∃ C > (0:ℝ),
    ∀ (L : (E →L[ℝ] E) →L[ℝ] ℝ) (B : E →L[ℝ] E),
    ‖L‖ ≤ K → (∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫) → (∀ v, ‖B v‖ ≤ ‖v‖ / a) →
    L B = (Module.finrank ℝ E : ℝ) →
    (∀ v, L (schRank (B v) (B v)) = ⟪B v,v⟫ ∧
      ‖v‖ ^ 2 ≤ schQuad (K^2/a) B v ∧ ⟪B v,v⟫ ≤ ‖v‖ ^ 2 / a) →
    ∀ (x : E) (r : ℝ), 0 < r → ∀ (u : E → ℝ) (J : ℝ), 0 ≤ J →
    (∀ w ∈ closedBall x r, ContDiffAt ℝ 2 u w ∧ |u w| ≤ J) →
    let H := fderiv ℝ (gradient u)
    let F := fun t => ∫ w, schDilation μ (schProfile (K^2/a) B) x t w • H w ∂μ
    ∀ M ≥ (0:ℝ), (∀ w ∈ closedBall x r, |L (H w)| ≤ N * Real.sqrt r * M) →
      ∃ v, HasDerivAt F v r ∧ ‖v‖ ≤ (C*M/2) / Real.sqrt r

theorem schFrozen_of_derivative (h : SchauderFrozenDerivative μ) : SchauderFrozenIBP μ := by
  intro a K N ha hk hn
  obtain ⟨C,hC,hc⟩ := schFrozen_average μ ha hk
  obtain ⟨D,hD,hd⟩ := h a K N ha hk hn
  refine ⟨C+D,by positivity,?_⟩
  intro L B hL hs hb ht hq x r hr u J hJ hu
  refine ⟨(hc B hb (fun v => (hq v).2.1) (fun v => (hq v).2.2) x r hr u J hJ hu).trans
    (mul_le_mul_of_nonneg_right (by linarith) hJ),?_⟩
  intro M hM hm
  obtain ⟨v,hv,hb'⟩ := hd L B hL hs hb ht hq x r hr u J hJ hu M hM hm
  exact ⟨v,hv,hb'.trans (by gcongr; linarith)⟩

theorem schEstimates_of_derivative (h : SchauderFrozenDerivative μ) :
    InteriorSchauderHalf E ∧ InteriorSchauderModulus E :=
  schauder_estimates_of_kernel μ (schKernel_of_frozen μ (schFrozen_of_derivative μ h))

end P21481
