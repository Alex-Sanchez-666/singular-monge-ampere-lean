import P21481.AlignPrincipalInputs
import P21481.HigherRankScale
import P21481.RotateInput
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem moving_frame_scale (L D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    (hrank : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap))
    {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {m : ℝ} (hm : 0 < m)
    (hb : Tendsto (fun i => (ENNReal.ofReal (s i) * angularMoment μ (D i:E →ₗ[ℝ] E)).toReal /
      volumeFactor (L i)) atTop (𝓝 m)) :
    let a := m / ((singularRadialMeasure μ).map Q (ball 0 1)).toReal
    0 < a ∧ Tendsto (fun i => s i / volumeFactor (L i)) atTop (𝓝 a) := by
  have aux (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
      ∃ φ : ℕ → ℕ, 0 < m / ((singularRadialMeasure μ).map Q (ball 0 1)).toReal ∧
        Tendsto (fun i => s (ψ (φ i)) / volumeFactor (L (ψ (φ i)))) atTop
          (𝓝 (m / ((singularRadialMeasure μ).map Q (ball 0 1)).toReal)) := by
    obtain ⟨φ,S,hφ,ht,hdom⟩ := align_principal_inputs (D ∘ ψ) Q (hD.comp hψ)
    refine ⟨φ,higher_rank_scale μ (fun i => L (ψ (φ i)))
      (fun i => (S i).toLinearEquiv.trans (D (ψ (φ i)))) Q ht hrank hdom
      (s:=fun i => s (ψ (φ i))) (fun _ => hs _) hm ?_⟩
    simp_rw [moment_rotate_input]
    exact hb.comp (hψ.comp hφ.tendsto_atTop)
  refine ⟨(aux id tendsto_id).choose_spec.1,?_⟩
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨φ,_,ht⟩ := aux ψ hψ
  exact ⟨φ,ht⟩
end P21481
