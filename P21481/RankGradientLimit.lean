import P21481.GradientTransport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem rank_gradient_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : ℕ → E → ℝ} {u : E → ℝ} (hc : ∀ n, ConvexOn ℝ (ball (0:E) 1) (F n))
    (hu : ConvexOn ℝ (ball (0:E) 1) u)
    (ht : ∀ x ∈ ball (0:E) 1, Tendsto (fun n => F n x) atTop (𝓝 (u x)))
    (hb : ∀ x ∈ ball (0:E) 1, ∃ M : ℝ, ∀ n, ∀ p ∈ slopes (ball 0 1) (F n) x, ‖p‖ ≤ M) :
    ∀ᵐ x ∂rankLaw μ, Tendsto (fun n => gradient (F n) x) atTop (𝓝 (gradient u x)) := by
  have hball : ∀ᵐ x ∂rankLaw μ, x ∈ ball (0:E) 1 := ae_restrict_mem measurableSet_ball
  filter_upwards [hball,rank_differentiable_ae μ hu,
    ae_all_iff.mpr (fun n => gradient_selection μ (hc n))] with x hx hd hs
  obtain ⟨M,hM⟩ := hb x hx
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨p,_,φ,hφ,hlim⟩ := (isCompact_closedBall (0:E) M).tendsto_subseq
    (x := fun i => gradient (F (ψ i)) x) (fun i => mem_closedBall_zero_iff.mpr (hM _ _ (hs _)))
  have hj := hψ.comp hφ.tendsto_atTop
  have hp : p ∈ slopes (ball 0 1) u x := by
    intro z hz
    apply le_of_tendsto_of_tendsto (((ht x hx).comp hj).add
      (hlim.inner (tendsto_const_nhds (x:=z-x)))) ((ht z hz).comp hj)
    exact Eventually.of_forall fun i => hs (ψ (φ i)) z hz
  rw [gradient_eq_slope isOpen_ball hx hd hp]
  exact ⟨φ,hlim⟩
end P21481
