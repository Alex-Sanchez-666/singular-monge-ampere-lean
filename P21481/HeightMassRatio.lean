import P21481.EntireMassBounds
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Nontrivial E] [BorelSpace E] in
theorem height_mass_ratio {M V : ℝ} {P : ℝ≥0∞} (hM : 0 < M) (hV : 0 < V)
    (hu : ENNReal.ofReal (1/2) * (ENNReal.ofReal (1/(M+1)) * P) ≤
      ENNReal.ofReal V * μ (closedBall (0:E) M))
    (hl : ENNReal.ofReal V * μ (ball (0:E) (1/2)) ≤
      ENNReal.ofReal (3/2) * (ENNReal.ofReal 3 * P)) :
    P ≠ ⊤ ∧ μ.real (ball (0:E) (1/2)) / (9/2) ≤ P.toReal / V ∧
      P.toReal / V ≤ 2*(M+1)*μ.real (closedBall (0:E) M) := by
  have hf : ENNReal.ofReal V * μ (closedBall (0:E) M) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  have hP : P ≠ ⊤ := by
    intro he
    rw [he,ENNReal.mul_top (by positivity),ENNReal.mul_top (by positivity)] at hu
    exact hf (top_unique hu)
  have h1 := ENNReal.toReal_mono hf hu
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP)) hl
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ V),
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1/2),
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1/(M+1)),
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 3/2),
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 3)] at h1 h2
  refine ⟨hP,?_,?_⟩
  · rw [measureReal_def,div_le_div_iff₀ (by norm_num) hV]
    linarith
  rw [measureReal_def,div_le_iff₀ hV]
  field_simp at h1
  linarith
end P21481
