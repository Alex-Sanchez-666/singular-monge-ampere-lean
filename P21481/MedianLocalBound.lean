import P21481.MedianVagueLimit
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem median_local_shrink {ι : Type*} {l : Filter ι} {s : ι → ℝ}
    (hs : Tendsto s l (𝓝 0)) {m : E} {X : Set E} (hX : X ∈ 𝓝 m)
    {K : Set E} (hk : IsCompact K) :
    ∀ᶠ i in l, ∀ x ∈ K, m+s i • x ∈ X := by
  obtain ⟨M,hM,h⟩ := hk.isBounded.exists_pos_norm_le
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hX
  have hl : Tendsto (fun i => ‖s i‖*M) l (𝓝 0) := by simpa using hs.norm.mul_const M
  filter_upwards [hl.eventually (gt_mem_nhds hδ)] with i hi
  intro x hx
  apply hd
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
  exact (mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _)).trans_lt hi

omit [Nontrivial E] in
theorem median_local_bound {ι : Type*} {l : Filter ι} {s : ι → ℝ}
    (hs : Tendsto s l (𝓝[>] 0)) {m : E} {X : Set E} (hX : X ∈ 𝓝 m)
    {p : E → ℝ} (hp : AEMeasurable p μ)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) :
    ∃ C > (0:ℝ), ∀ K : Set E, IsCompact K → ∀ᶠ i in l,
      AEMeasurable (fun x => p (m+s i • x)) μ ∧
      ∀ᵐ x ∂μ, x ∈ K → ‖p (m+s i • x)‖ ≤ C := by
  obtain ⟨c,C,hc,hC,h⟩ := hb (‖m‖+1) (by positivity)
  refine ⟨C,hc.trans_le hC,?_⟩
  intro K hk
  have he : X ∩ ball 0 (‖m‖+1) ∈ 𝓝 m :=
    inter_mem hX (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
  filter_upwards [hs.eventually self_mem_nhdsWithin,
    median_local_shrink (tendsto_nhds_of_tendsto_nhdsWithin hs) he hk] with i hi h1
  have hq := (quasiMeasurePreserving_add_left μ m).comp
    (μ.quasiMeasurePreserving_smul (show 0 < s i from hi).ne')
  refine ⟨hp.comp_quasiMeasurePreserving hq,?_⟩
  filter_upwards [hq.ae h] with x hx
  intro hx'
  obtain ⟨h2,h3⟩ := hx (h1 x hx')
  change c ≤ p (m+s i • x) at h2
  rw [Real.norm_of_nonneg (hc.le.trans h2)]
  exact h3
end P21481
