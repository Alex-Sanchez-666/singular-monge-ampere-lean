import P21481.BlowupData
open Filter Topology Metric
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {d : ℕ} [NeZero d] (q : SectionBlowup u d)

/-- Uniform in the axis index, which may depend on the height. -/
theorem axis_to_height (i : ℕ → Fin d) :
    Tendsto (fun n => (q.p n).l (i n) / q.t n) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  filter_upwards [q.width (max M 1) (lt_max_of_lt_right zero_lt_one)] with n hn
  exact (le_max_left _ _).trans ((le_div_iff₀ (q.heights n).1).mpr (hn (i n)))

theorem eventually_dilated_diam {v : ℝ} (hv : 1 ≤ v) :
    ∀ᶠ n in atTop, diam (sectionAt (closedBall (0:E) q.R) u (v*q.t n)) ≤
      v^(1/((d+1:ℕ):ℝ))*diam (sectionAt (closedBall (0:E) q.R) u (q.t n)) := by
  have he : Tendsto (fun n => v*q.t n) atTop (𝓝 0) := by
    simpa using q.small.const_mul v
  filter_upwards [he.eventually (gt_mem_nhds q.cutoff)] with n hn
  exact q.envelope n v ⟨hv,(le_div_iff₀ (q.heights n).1).mpr (le_of_lt hn)⟩
end P21481
