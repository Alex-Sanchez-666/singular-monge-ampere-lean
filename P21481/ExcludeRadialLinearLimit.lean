import P21481.ModesLemma
import P21481.QualitativeStability
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exclude_radial_linear_limit (hd : 1 < Module.finrank ℝ E)
    (spec : SphericalHarmonicSeparation E) {F : ℕ → E → ℝ} {Z : E → ℝ}
    (hb : ∀ i x, |F i x| ≤ ‖x‖^(1+(Module.finrank ℝ E:ℝ)⁻¹))
    (hn : ∀ i, ∃ y : E, ‖y‖ = 1 ∧ 1/2 < |F i y|)
    (hc : TendstoLocallyUniformlyOn F Z atTop {x : E | x ≠ 0}) :
    ¬ RadialLinearSolution Z := by
  intro hs
  have hz := modes_lemma hd spec hs (C := 1) (by
    intro x hx
    rw [one_mul]
    exact le_of_tendsto (hc.tendsto_at hx).abs (Eventually.of_forall fun i => hb i x))
  have hsub : sphere (0:E) 1 ⊆ {x : E | x ≠ 0} := by
    intro x hx
    simp only [mem_sphere,dist_zero_right] at hx
    exact norm_pos_iff.mp (by rw [hx]; norm_num)
  have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_sphere (0:E) 1)).mp (hc.mono hsub)
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp ht (1/2) (by norm_num)).exists
  obtain ⟨y,hy,hy'⟩ := hn i
  have hym : y ∈ sphere (0:E) 1 := by simpa [mem_sphere] using hy
  have h := hi y hym
  rw [hz y (hsub hym),dist_comm,Real.dist_eq,sub_zero] at h
  exact hy'.not_ge h.le

end P21481
