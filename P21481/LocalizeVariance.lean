import P21481.ApproximateVariance
import P21481.MovingLossLimit
open Set Metric Filter Topology MeasureTheory
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Restrict the loss before clipping the centers. No global bound on the
test is needed, and only the energy needs a global integrable majorant. -/
theorem localize_variance {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A : Set X} (ha : MeasurableSet A) {Z : X → E} {R : ℝ} (hr : 0 ≤ R)
    (hb : ∀ x ∈ A, ‖Z x‖ ≤ R) {W : X → ℝ} {G : X → ℝ≥0∞}
    (hm : ∀ a : E, Measurable fun x => ENNReal.ofReal (W x) * ENNReal.ofReal (‖Z x - a‖^2))
    (hg : Measurable G) (hi : (∫⁻ x, G x ∂μ) ≠ ∞)
    {q : ℕ → X → ℝ≥0∞} (hq : ∀ n, Measurable (q n)) (hd : ∀ n x, q n x ≤ 1)
    (ht : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (A.indicator (fun _ => 1) x)))
    (hl : ∀ n, ∃ a : E, (∫⁻ x, q n x * (ENNReal.ofReal (W x) *
      ENNReal.ofReal (‖Z x - a‖^2)) ∂μ) ≤ ∫⁻ x, q n x * G x ∂μ) :
    ∃ a : E, (∫⁻ x in A, ENNReal.ofReal (W x) * ENNReal.ofReal (‖Z x - a‖^2) ∂μ) ≤
      ∫⁻ x in A, G x ∂μ := by
  let F := fun (a : E) x => ENNReal.ofReal (W x) * ENNReal.ofReal (‖Z x - a‖^2)
  simp only [← lintegral_indicator ha]
  refine approximate_variance μ (F := fun n a => A.indicator (fun x => q n x * F a x))
    (G := fun n x => q n x * G x) (H := G)
    (fun n a => (((hq n).mul (hm a)).indicator ha).aemeasurable)
    (fun n => (hq n).mul hg) ?_ hi ?_ ?_ (isCompact_closedBall (0:E) (2*R)) ?_
  · exact fun n => Eventually.of_forall fun x => mul_le_of_le_one_left bot_le (hd n x)
  · filter_upwards [ae_lt_top hg hi] with x hx
    refine ⟨_,le_rfl,?_⟩
    have hh := ENNReal.Tendsto.mul_const (ht x) (b := G x) (Or.inr hx.ne)
    by_cases hx : x ∈ A <;> simpa [hx] using hh
  · refine Eventually.of_forall fun x φ hφ a p hp => ?_
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx,F]
      have hh : Tendsto (fun n => q (φ n) x) atTop (𝓝 1) := by
        simpa only [indicator_of_mem hx,Function.comp_def] using (ht x).comp hφ.tendsto_atTop
      simpa only [one_mul] using ENNReal.Tendsto.mul hh (Or.inl one_ne_zero)
        (moving_loss_limit (W := fun _ => W x) (Z := fun _ => Z x)
          tendsto_const_nhds tendsto_const_nhds φ hφ a p hp) (Or.inr ENNReal.one_ne_top)
    simp only [indicator_of_notMem hx]
    exact tendsto_const_nhds
  · intro n
    obtain ⟨a,ha'⟩ := hl n
    refine ⟨_,clipCenter_mem hr a,le_trans ?_ ha'⟩
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (clipCenter_le (hb x hx) a)) bot_le) bot_le
    rw [indicator_of_notMem hx]
    exact bot_le

end P21481
