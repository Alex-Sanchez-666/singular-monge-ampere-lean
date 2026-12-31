import P21481.SingularPolar
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem projected_shell_null (Q : E →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    singularRadialMeasure μ {x | ‖Q x‖ = r} = 0 := by
  let A := {x | ‖Q x‖ = r}
  have hA : MeasurableSet A := (isClosed_eq Q.continuous.norm continuous_const).measurableSet
  rw [← lintegral_indicator_one hA,
    singular_polar_integral μ _ (measurable_one.indicator hA)]
  suffices h : ∀ θ : sphere (0:E) 1, ∫⁻ s in Ioi (0:ℝ),
      A.indicator (1 : E → ℝ≥0∞) (s • (θ:E)) ∂volume = 0 by
    simp_rw [h]
    simp
  intro θ
  refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans (by simp)
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ r / ‖Q (θ:E)‖ := by
    rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioi,
    ae_restrict_of_ae (s:=Ioi (0:ℝ)) hne] with s hs hn
  apply indicator_of_notMem
  intro he
  change ‖Q (s • (θ:E))‖ = r at he
  rw [map_smul,norm_smul,Real.norm_of_nonneg (le_of_lt (show 0 < s from hs))] at he
  have hp : ‖Q (θ:E)‖ ≠ 0 := fun h => hr.ne (by simpa [h] using he)
  exact hn ((eq_div_iff hp).mpr he)
end P21481
