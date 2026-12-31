import P21481.HigherRankScale
import P21481.PrincipalDomination
import P21481.ProjectedScaleTransfer
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem principal_projected_limit {d : ℕ} (v : OrthonormalBasis (Fin d) ℝ E)
    (w : ℕ → OrthonormalBasis (Fin d) ℝ E) (l : ℕ → Fin d → ℝ)
    (T L D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    (ha : ∀ n i, D n (v i) = l n i • w n i)
    (hrank : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap))
    {s ε : ℕ → ℝ} (hs : ∀ i, 0 < s i) (he : Tendsto ε atTop (𝓝 0))
    (hDT : ∀ i x, D i (T i x) = s i • x) (ν : ℕ → Measure E)
    (hν : ∀ i (A : Set E), MeasurableSet A →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ A ≤ ν i A ∧
      ν i A ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ A)
    {m : ℝ} (hm : 0 < m)
    (hb : Tendsto (fun i => (ENNReal.ofReal (s i) * angularMoment μ (D i:E →ₗ[ℝ] E)).toReal /
      volumeFactor (L i)) atTop (𝓝 m)) :
    let a := m / ((singularRadialMeasure μ).map Q (ball 0 1)).toReal
    0 < a ∧ ∀ (f : E → ℝ≥0∞) (R : ℝ) (M : ℝ≥0∞), M ≠ ∞ →
      Continuous f → (∀ x, f x ≤ M) → (∀ x, R < ‖x‖ → f x = 0) →
      Tendsto (fun i => ∫⁻ x, f x ∂((ENNReal.ofReal (volumeFactor (L i)))⁻¹ •
        (ν i).map (T i).symm)) atTop
        (𝓝 (∫⁻ x, f x ∂(ENNReal.ofReal a • (singularRadialMeasure μ).map Q))) := by
  have hd := principal_domination v w l _ Q hD ha
  obtain ⟨hp,ht⟩ := higher_rank_scale μ L D Q hD hrank hd hs hm hb
  refine ⟨hp,?_⟩
  intro f R M hM hf hbound hzero
  rw [lintegral_smul_measure,smul_eq_mul]
  apply projected_scale_transfer μ T L D hs he hDT ν hν hp ht f
  exact projected_lintegral_limit (singularRadialMeasure μ) _ Q hD
    (by norm_num : (0:ℝ) ≤ 2) hM hd (projected_cylinder_finite μ Q hrank (2*R))
    hf.measurable (Eventually.of_forall fun _ => hf.continuousAt) hbound hzero
end P21481
