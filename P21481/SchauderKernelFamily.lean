import P21481.SchauderDilationLocal
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {a K : ℝ}

/-- The same frozen matrix works for all radii and all local integrands.
The coefficient field is only constrained on the open unit ball. -/
theorem schKernel_family (ha : 0 < a) (hk : 0 < K)
    {L : E → (E →L[ℝ] E) →L[ℝ] ℝ}
    (hl : ∀ x ∈ ball (0:E) 1, ‖L x‖ ≤ K ∧
      ∀ v, a * ‖v‖ ^ 2 ≤ L x ((innerSL ℝ v).smulRight v)) :
    ∃ B : E → E →L[ℝ] E, ∀ x ∈ ball (0:E) 1,
      (∀ v, schMatrix (L x) (B x v) = v) ∧
      (∀ v, B x (schMatrix (L x) v) = v) ∧
      (∀ v w, ⟪B x v,w⟫ = ⟪v,B x w⟫) ∧
      (∀ v, ‖B x v‖ ≤ ‖v‖ / a) ∧ L x (B x) = (Module.finrank ℝ E : ℝ) ∧
      (∀ v, L x (schRank (B x v) (B x v)) = ⟪B x v,v⟫ ∧
        ‖v‖ ^ 2 ≤ schQuad (K^2/a) (B x) v ∧ ⟪B x v,v⟫ ≤ ‖v‖ ^ 2 / a) ∧
      ∀ r : ℝ, 0 < r → ∀ H : E → E →L[ℝ] E, ContinuousOn H (closedBall x r) →
        let k := schDilation μ (schProfile (K^2/a) (B x)) x r
        Integrable k μ ∧ (∫ w, k w ∂μ) = 1 ∧
        (∀ w, 0 ≤ k w) ∧ (∀ w ∉ closedBall x r, k w = 0) ∧
        Integrable (fun w => k w • H w) μ := by
  classical
  have h := fun x hx => schMetric_exists ha hk (hl x hx).1 (hl x hx).2
  let B := fun x => if hx : x ∈ ball (0:E) 1 then (h x hx).choose else 0
  refine ⟨B,?_⟩
  intro x hx
  dsimp only [B]
  simp only [hx,↓reduceDIte]
  obtain ⟨hr,hi,hs,hn,ht,hb⟩ := (h x hx).choose_spec
  exact ⟨hr,hi,hs,hn,ht,hb,fun _ hp _ hc =>
    schDilation_local μ ha hk (fun v => (hb v).2.1) (fun v => (hb v).2.2) hp hc⟩

end P21481
