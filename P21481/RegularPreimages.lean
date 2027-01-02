import P21481.ContractionNull
import P21481.MintyGraph
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}

/-- Almost every point in the image has only regular preimages.
The exceptional sets need not be measurable. -/
theorem contraction_regular_preimages {S : Set E} {T : E → E} (h : LipschitzOnWith 1 T S) :
    ∀ᵐ x ∂μ, ∀ y ∈ S, T y = x →
      ∃ L : E ≃L[ℝ] E, HasFDerivWithinAt T (L : E →L[ℝ] E) S y := by
  let B := {y ∈ S | ¬ DifferentiableWithinAt ℝ T S y}
  have hb : μ B = 0 := by
    apply measure_mono_null _ (ae_iff.mp (h.ae_differentiableWithinAt_of_mem (μ:=μ)))
    intro y hy
    exact fun he => hy.2 (he hy.1)
  have hB := contraction_image_null μ (h.mono (show B ⊆ S from fun _ hy => hy.1)) hb
  let A := fderivWithin ℝ T S
  let C := {y ∈ S | DifferentiableWithinAt ℝ T S y ∧ (A y).det = 0}
  have hC : μ (T '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f':=A)
      (fun _ hy => hy.2.1.hasFDerivWithinAt.mono (fun _ hz => hz.1))
      (fun _ hy => hy.2.2)
  filter_upwards [show ∀ᵐ x ∂μ, x ∉ T '' B by simpa only [ae_iff,not_not,ofPred_mem_eq] using hB,
    show ∀ᵐ x ∂μ, x ∉ T '' C by simpa only [ae_iff,not_not,ofPred_mem_eq] using hC] with x hx hx'
  intro y hy he
  have hd : DifferentiableWithinAt ℝ T S y := by
    by_contra hn
    exact hx ⟨y,⟨hy,hn⟩,he⟩
  have hn : (A y).det ≠ 0 := fun hz => hx' ⟨y,⟨hy,hd,hz⟩,he⟩
  exact ⟨((A y).toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv,hd.hasFDerivWithinAt⟩
end P21481
