import P21481.RankOneProjectedLimit
import P21481.HigherRankProjectedLimit
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


def ProjectedViewLaw (Q : E →L[ℝ] E) (m : ℝ) (ρ : Measure E) : Prop :=
  (Module.finrank ℝ (LinearMap.range Q.toLinearMap) = 1 ∧
    ∃ e : E, ‖e‖ = 1 ∧ (∀ x, ⟪e,Q x⟫ • e = Q x) ∧ ρ = ENNReal.ofReal m • twoPoleLaw e) ∨
  (2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap) ∧
    let P := (singularRadialMeasure μ).map Q
    let a := m / (P (ball 0 1)).toReal
    0 < a ∧ ρ = ENNReal.ofReal a • P)

theorem projected_view_limit (hd : 1 < Module.finrank ℝ E)
    (T L D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    (hQ : ‖Q‖ = 1)
    {s ε : ℕ → ℝ} (hs : ∀ i, 0 < s i) (he : Tendsto ε atTop (𝓝 0))
    (hDT : ∀ i x, D i (T i x) = s i • x) (ν : ℕ → Measure E)
    (hν : ∀ i (A : Set E), MeasurableSet A →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ A ≤ ν i A ∧
      ν i A ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ A)
    {m : ℝ} (hm : 0 < m)
    (hb : Tendsto (fun i => (ENNReal.ofReal (s i) * angularMoment μ (D i:E →ₗ[ℝ] E)).toReal /
      volumeFactor (L i)) atTop (𝓝 m)) :
    ∃ ρ : Measure E, ProjectedViewLaw μ Q m ρ ∧
      ∀ f : E → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (f x) ∂((ENNReal.ofReal (volumeFactor (L i)))⁻¹ •
        (ν i).map (T i).symm)) atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂ρ)) := by
  have hpos : Module.finrank ℝ (LinearMap.range Q.toLinearMap) ≠ 0 := by
    intro hz
    have h := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
    have h0 : Q = 0 := by ext x; exact LinearMap.congr_fun h x
    simp [h0] at hQ
  by_cases hr : Module.finrank ℝ (LinearMap.range Q.toLinearMap) = 1
  · obtain ⟨e,hu,hq,ht⟩ := rank_one_projected_limit μ hd T L D Q hD hr hs he hDT ν hν hm hb
    exact ⟨_,Or.inl ⟨hr,e,hu,hq,rfl⟩,ht⟩
  have hk : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap) := by omega
  obtain ⟨hp,ht⟩ := higher_rank_projected_limit μ T L D Q hD hk hs he hDT ν hν hm hb
  refine ⟨_,Or.inr ⟨hk,hp,rfl⟩,?_⟩
  intro f hf hc _
  obtain ⟨R,_,hr⟩ := hc.isCompact.isBounded.subset_ball_lt 0 (0:E)
  obtain ⟨M,hM,hb'⟩ := (hc.isCompact.image hf).isBounded.exists_pos_norm_le
  have hz (x : E) (hx : x ∉ tsupport f) : f x = 0 := by
    by_contra h
    exact hx (subset_closure (show x ∈ Function.support f from h))
  apply ht (fun x => ENNReal.ofReal (f x)) R (ENNReal.ofReal M) ENNReal.ofReal_ne_top
    hf.measurable.ennreal_ofReal (Eventually.of_forall fun _ =>
      (ENNReal.continuous_ofReal.comp hf).continuousAt)
  · intro x
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : x ∈ tsupport f
    · exact (le_abs_self _).trans (hb' _ ⟨x,hx,rfl⟩)
    rw [hz x hx]
    exact hM.le
  intro x hx
  rw [hz x (fun hh => hx.not_ge (mem_ball_zero_iff.mp (hr hh)).le),ENNReal.ofReal_zero]
end P21481
