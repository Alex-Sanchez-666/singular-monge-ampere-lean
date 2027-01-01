import P21481.MedianLocalBound
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [Nontrivial E] in
theorem median_error_bound {X : Set E} {p : E → ℝ} (ho : IsOpen X)
    (hp : AEMeasurable p μ) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (m : E) (b : ℝ) {ι : Type*} {l : Filter ι} {s : ι → ℝ} (hs : Tendsto s l (𝓝[>] 0)) :
    let q := fun i x => p (m+s i • x) - X.indicator (fun _ => b) (m+s i • x)
    ∃ C > (0:ℝ), ∀ K : Set E, IsCompact K → ∀ᶠ i in l,
      AEMeasurable (q i) μ ∧ ∀ᵐ x ∂μ, x ∈ K → ‖q i x‖ ≤ C := by
  intro q
  obtain ⟨c,C,hc,hC,h⟩ := hb (‖m‖+1) (by positivity)
  refine ⟨C+‖b‖,add_pos_of_pos_of_nonneg (hc.trans_le hC) (norm_nonneg _),?_⟩
  intro K hk
  have he : ball 0 (‖m‖+1) ∈ 𝓝 m :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith))
  filter_upwards [hs.eventually self_mem_nhdsWithin,
    median_local_shrink (tendsto_nhds_of_tendsto_nhdsWithin hs) he hk] with i hi h1
  have hq := (quasiMeasurePreserving_add_left μ m).comp
    (μ.quasiMeasurePreserving_smul (show 0 < s i from hi).ne')
  refine ⟨(hp.sub ((measurable_const.indicator ho.measurableSet).aemeasurable :
    AEMeasurable (X.indicator (fun _ => b)) μ)).comp_quasiMeasurePreserving hq,?_⟩
  filter_upwards [hq.ae h] with x hx
  intro hx'
  unfold q
  by_cases hy : m+s i • x ∈ X
  · obtain ⟨h2,h3⟩ := hx ⟨hy,h1 x hx'⟩
    change c ≤ p (m+s i • x) at h2
    rw [indicator_of_mem hy]
    exact (norm_sub_le _ _).trans (add_le_add
      ((Real.norm_of_nonneg (hc.le.trans h2)).trans_le h3) le_rfl)
  rw [hz _ hy,indicator_of_notMem hy,sub_zero,norm_zero]
  exact add_nonneg (hc.le.trans hC) (norm_nonneg _)
end P21481
