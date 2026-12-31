import P21481.CompactOfTailLipschitz
import P21481.ErrorLipschitz
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem normalized_error_compact (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E) (hd : 1 < Module.finrank ℝ E)
    {A ε : ℕ → ℝ} {v : ℕ → EntirePotential μ}
    (hA : Tendsto A atTop (𝓝 0)) (hε : Tendsto (fun i => ε i / A i) atTop (𝓝 0))
    (ha : ∀ i, 0 < A i) (hu : ∀ i, (v i).Pinched (ε i)) :
    let d := Module.finrank ℝ E
    let κ := 1+(d:ℝ)⁻¹
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    (∀ i z, |(v i).f z - W z| ≤ A i * ‖z‖^κ) →
    ∃ (Z : E → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun i z => ((v (φ i)).f z - W z) / A (φ i))
        Z atTop {x : E | x ≠ 0} := by
  intro d κ W hb
  obtain ⟨e,he,L,_,h⟩ := error_lipschitz μ dir cmp reg sch hd
  let F := fun i z => ((v i).f z - W z) / A i
  refine compact_of_tail_lipschitz F L (show 0 < κ by unfold κ; positivity) ?_ ?_
  · intro i x
    unfold F
    rw [abs_div,abs_of_pos (ha i),div_le_iff₀ (ha i),mul_comm]
    exact hb i x
  filter_upwards [hA.eventually (gt_mem_nhds he),hε.eventually (gt_mem_nhds zero_lt_one)]
    with i hi hj
  have ht : ε i ≤ A i := by simpa using (div_le_iff₀ (ha i)).mp hj.le
  exact h (A i) ⟨ha i,hi.le⟩ _ ((hu i).mono ht) (hb i)

end P21481
