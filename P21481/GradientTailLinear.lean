import P21481.ProjectedConjugate
import P21481.Dyadic
import P21481.Contract
import P21481.SectionRankTail
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem gradient_tail_linear (μ : Measure E) [μ.IsAddHaarMeasure] {R δ : ℝ}
    (hδ : 0 < δ) : ∃ C : ℝ, ∀ (D : Set E) (f : E → ℝ) (v : ℝ), 0 < v →
    IsOpen D → ConvexOn ℝ D f → (∀ x ∈ D, 0 ≤ f x ∧ f x ≤ v) →
    D ⊆ closedBall (0:E) R →
    μ.real ({x | δ ≤ ‖gradient f x‖} ∩ D) ≤ C * v := by
  let M := μ (closedBall (0:E) (R+1))
  refine ⟨((Module.finrank ℝ E : ℝ) * (M.toReal + M.toReal)) / δ,?_⟩
  intro D f v hv ho hc hb hs
  have hg : Measurable (fun x => ENNReal.ofReal ‖gradient f x‖) :=
    (gradient_measurable _).norm.ennreal_ofReal
  have h := (mul_meas_ge_le_lintegral (μ := μ.restrict D) hg (ENNReal.ofReal δ)).trans
    (gradient_variation μ hv.le ho hc hb hs)
  have hm : MeasurableSet {x | δ ≤ ‖gradient f x‖} :=
    measurableSet_le measurable_const (gradient_measurable _).norm
  have he : ENNReal.ofReal δ * μ ({x | δ ≤ ‖gradient f x‖} ∩ D) ≤ chordBound μ R v := by
    rw [← Measure.restrict_apply hm]
    exact (mul_le_mul_of_nonneg_left
      (measure_mono (fun x hx => ENNReal.ofReal_le_ofReal hx)) zero_le).trans h
  have hl := ENNReal.toReal_mono (chordBound_lt_top μ R v).ne he
  have hf : ENNReal.ofReal v * μ (closedBall (0:E) (R+1)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  simp only [chordBound,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hδ.le,
    ENNReal.toReal_add hf hf,ENNReal.toReal_ofReal hv.le] at hl
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ,measureReal_def]
  unfold M
  linarith

end P21481
