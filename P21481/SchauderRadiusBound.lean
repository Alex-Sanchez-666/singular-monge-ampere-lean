import P21481.SchauderRadiusArithmetic
import P21481.SchauderRadiusTransfer
import P21481.SmoothPlus
open scoped ContDiff
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Bound the integral of the differentiated kernel before exchanging
integration and differentiation. -/
theorem schRadius_bound :
  ∀ a K N : ℝ, 0 < a → 0 < K → 0 < N → ∃ C > (0:ℝ),
    ∀ (L : (E →L[ℝ] E) →L[ℝ] ℝ) (B : E →L[ℝ] E),
    ‖L‖ ≤ K → (∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫) → (∀ v, ‖B v‖ ≤ ‖v‖ / a) →
    L B = (Module.finrank ℝ E : ℝ) →
    (∀ v, L (schRank (B v) (B v)) = ⟪B v,v⟫ ∧
      ‖v‖ ^ 2 ≤ schQuad (K^2/a) B v ∧ ⟪B v,v⟫ ≤ ‖v‖ ^ 2 / a) →
    ∀ (x : E) (r : ℝ), 0 < r → ∀ (u : E → ℝ) (J : ℝ), 0 ≤ J →
    (∀ w ∈ closedBall x r, ContDiffAt ℝ 2 u w ∧ |u w| ≤ J) →
    let H := fderiv ℝ (gradient u)
    ∀ M ≥ (0:ℝ), (∀ w ∈ closedBall x r, |L (H w)| ≤ N * Real.sqrt r * M) →
      ‖∫ w, deriv (fun t => schDilation μ (schProfile (K^2/a) B) x t w) r • H w ∂μ‖ ≤
        (C*M/2) / Real.sqrt r := by
  intro a K N ha hk hn
  let c := K^2/a
  have hc : 0 < c := by unfold c; positivity
  let V := μ.real (closedBall (0:E) 1)
  let W := μ.real (ball (0:E) (a/(2*K)))
  have hv : 0 ≤ V := measureReal_nonneg
  have hw : 0 < W := ENNReal.toReal_pos (measure_ball_pos μ _ (by positivity)).ne'
    measure_ball_lt_top.ne
  obtain ⟨T,ht,hT⟩ := schPotential_uniform (E:=E) c (1/a)
  refine ⟨T*V*N/(c*W)+1,by positivity,?_⟩
  intro L B _ hs hb htr hq x r hr u J _ hu H M hm hM
  have hB : ‖B‖ ≤ 1/a := by
    apply B.opNorm_le_bound (by positivity)
    intro v
    exact (hb v).trans_eq (by ring)
  have hl : ∀ v, ‖v‖ ^ 2 ≤ schQuad c B v := fun v => (hq v).2.1
  obtain ⟨hp,hz⟩ := schProfile_mass μ ha hk hl (fun v => (hq v).2.2)
  have he := schRadius_transfer μ hc hr hs htr (fun v => (hq v).1) hl
    (hp.trans_le hz) (x:=x) (u:=u) (fun w hw => (hu w hw).1)
  have hbound := schWeighted_bound μ hr (by positivity : 0 ≤ N*Real.sqrt r*M)
    ((schPotential_smooth c B).of_le (by norm_num)) (schPotential_zero hl) (hT B hB)
    (g:=fun w => L (H w)) hM
  change ‖∫ w, deriv (fun t => schDilation μ (schProfile c B) x t w) r •
    fderiv ℝ (gradient u) w ∂μ‖ ≤ _
  dsimp only at he
  rw [he,norm_smul,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans
  apply (schRadius_arithmetic (Module.finrank ℝ E) hr hc hw hz ht.le hn.le hm hv).trans
  gcongr
  linarith

end P21481
