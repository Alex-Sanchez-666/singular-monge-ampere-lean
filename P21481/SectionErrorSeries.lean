import P21481.SectionGeometricDecay
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


noncomputable def sectionError (a H s : ℝ) (i : ℕ) :=
  H * Real.sqrt (s/4 * (1/2:ℝ)^i) / a

theorem section_error_summable (a H : ℝ) (hs : 0 < s) :
    Summable (sectionError a H s) := by
  have hq : Real.sqrt (1/2) < 1 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have h := summable_geometric_of_lt_one (Real.sqrt_nonneg _) hq
  convert (h.mul_left (H * Real.sqrt (s/4))).div_const a using 1
  ext i
  unfold sectionError
  have hp : Real.sqrt ((1/2:ℝ)^i) = Real.sqrt (1/2)^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [Real.sqrt_mul (by positivity : 0 ≤ s/4),hp,
    mul_assoc]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem section_error_control {H : ℝ} {i : ℕ} (ha : 0 < a) (hH : 0 ≤ H)
    (hx : a ≤ f x) (hD : D ⊆ ball x (s/4 * (1/2:ℝ)^i))
    (hf : ∀ y ∈ D, |f y - f x| ≤ H * Real.sqrt ‖y-x‖) :
    ∀ y ∈ D, |f y - f x| ≤ sectionError a H s i * f x := by
  intro y hy
  have hl : ‖y-x‖ ≤ s/4 * (1/2:ℝ)^i := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp (hD hy)).le
  apply (hf y hy).trans
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) hH).trans
  unfold sectionError
  exact le_trans (div_mul_cancel₀ _ ha.ne').symm.le
    (mul_le_mul_of_nonneg_left hx (by positivity))
end P21481
