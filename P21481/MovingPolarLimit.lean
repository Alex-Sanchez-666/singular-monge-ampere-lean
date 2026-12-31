import P21481.CompactGainEventually
import P21481.MovingOpenLower
import P21481.MovingClosedUpper
import P21481.AngularLocallyFinite
import P21481.PolarLevelNull
import P21481.StrictPolarMass
import P21481.CompactTestLimit
import P21481.BodyGainLimit
import P21481.BodyGainRank
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem moving_polar_limit {σ : ℕ → Measure E} {ρ α : Measure E} {W : Submodule ℝ E}
    (hs : CompactTestLimit σ ρ) (h : AngularRepresentation W ρ α)
    {A : ℕ → NonemptyCompacts E} {K : NonemptyCompacts E}
    (ha : Tendsto A atTop (𝓝 K)) {v : ℝ} (hv : 0 < v)
    {M : ℝ≥0∞} (hf : M < ∞)
    (ht : ∀ (i n : ℕ), (n:ℝ≥0∞) *
      σ i {x | bodyGain (A i) x 0 < v ∧ (n:ℝ) ≤ ‖x‖} ≤ M) :
    Tendsto (fun i => σ i {x | bodyGain (A i) x 0 < v}) atTop
      (𝓝 (∫⁻ θ, ENNReal.ofReal v / ENNReal.ofReal (bodyGain K θ 0) ∂α)) := by
  let := h.locallyFinite
  rw [← strict_polar_mass h K hv]
  have he : ρ {x | bodyGain K x 0 ≤ v} = ρ {x | bodyGain K x 0 < v} := by
    apply measure_congr
    have hn : ∀ᵐ x ∂ρ, bodyGain K x 0 ≠ v := by
      rw [ae_iff]
      simpa using polar_level_null h K hv
    filter_upwards [hn] with x hx
    exact propext ⟨fun hle => lt_of_le_of_ne hle hx, fun hlt => le_of_lt hlt⟩
  refine tendsto_order.2 ⟨fun a ha' => ?_,fun b hb => ?_⟩
  · refine moving_open_lower hs (isOpen_lt (bodyGain_rank_continuous K 0) continuous_const)
      (S := fun i => {x | bodyGain (A i) x 0 < v}) ?_ ha'
    intro L hl hL
    exact compact_gain_eventually ha hl isOpen_Iio (fun _ hx => hL hx)
  rw [← he] at hb
  refine moving_closed_upper hs (isClosed_le (bodyGain_rank_continuous K 0) continuous_const)
    (S := fun i => {x | bodyGain (A i) x 0 < v}) ?_ hf ht hb
  intro L hl hL
  have hu := compact_gain_eventually ha hl (isOpen_Ioi (a := v))
    (fun x hx => lt_of_not_ge (show ¬ bodyGain K x 0 ≤ v from hL hx))
  filter_upwards [hu] with i hi
  exact fun x hx hlt => (show v < bodyGain (A i) x 0 from hi x hx).not_ge (le_of_lt hlt)

end P21481
