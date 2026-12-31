import P21481.DirectionalIntegral
import P21481.NormDirectionSum
open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def chordBound (μ : Measure E) (R v : ℝ) : ℝ≥0∞ :=
  let B := ENNReal.ofReal v * μ (closedBall (0:E) (R+1))
  (Module.finrank ℝ E : ℝ≥0∞) * (B + B)

omit [BorelSpace E] in
theorem chordBound_lt_top (μ : Measure E) [μ.IsAddHaarMeasure] (R v : ℝ) :
    chordBound μ R v < ∞ := by
  have h := (isCompact_closedBall (0:E) (R+1)).measure_lt_top (μ := μ)
  unfold chordBound
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h⟩)

theorem gradient_variation (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} {f : E → ℝ} {v R : ℝ} (hv : 0 ≤ v)
    (ho : IsOpen D) (hc : ConvexOn ℝ D f) (hb : ∀ x ∈ D, 0 ≤ f x ∧ f x ≤ v)
    (hs : D ⊆ closedBall (0:E) R) :
    (∫⁻ x in D, ENNReal.ofReal ‖gradient f x‖ ∂μ) ≤ chordBound μ R v := by
  let b := stdOrthonormalBasis ℝ E
  let F := fun (e x : E) => ENNReal.ofReal ⟪gradient f x,e⟫
  have hm (e : E) : Measurable (F e) :=
    ((show Continuous (fun p : E => ⟪p,e⟫) by fun_prop).measurable.comp (gradient_measurable f)).ennreal_ofReal
  let B := ENNReal.ofReal v * μ (closedBall (0:E) (R+1))
  calc
    _ ≤ ∫⁻ x in D, ∑ i, (F (b i) x + F (-b i) x) ∂μ :=
      lintegral_mono (fun x => norm_le_direction_sum b (gradient f x))
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), (B + B) := by
      rw [lintegral_finsetSum (f := fun i x => F (b i) x + F (-b i) x) _
        (fun i _ => (hm _).add (hm _))]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [lintegral_add_left (hm _)]
      exact add_le_add (directional_integral_le μ hv ho hc hb hs (b.orthonormal.1 i))
        (directional_integral_le μ hv ho hc hb hs (e := -b i) (by rw [norm_neg,b.orthonormal.1 i]))
    _ = _ := by simp [chordBound,B,nsmul_eq_mul,mul_add]

end P21481
