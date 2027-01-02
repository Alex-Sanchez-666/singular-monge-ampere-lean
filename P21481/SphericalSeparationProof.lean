import P21481.AnnulusCancel
import P21481.PowerAngularPair
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => C(sphere (0:E) 1,ℝ)

theorem trace_prod_integrable [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hk : HasCompactSupport f) :
    Integrable (fun x => f x * ambientTraceSum g x) μ := by
  unfold ambientTraceSum
  simp_rw [Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  simp_rw [← kernel_twice hg]
  exact (hf.continuous.mul (kernelD_continuous (kernelD_smooth hg _) _)).integrable_of_hasCompactSupport
    hk.mul_right

theorem annular_symmetry [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (p : sphere (0:E) 1) (A B U V : X)
    (h : AngularLaplacianPair A B) (k : AngularLaplacianPair U V) :
    annularFunctional μ p (A * V) = annularFunctional μ p (B * U) := by
  obtain ⟨f,hf,hf',he,hf0⟩ := annulus_extension h
  obtain ⟨g,hg,hg',hd,hg0⟩ := annulus_extension k
  have hi : Integrable (fun x => ambientTraceSum f x * g x) μ := by
    simpa only [mul_comm] using trace_prod_integrable μ hg hf hg'
  change (∫ x, annularLift p (A * V) x ∂μ) = ∫ x, annularLift p (B * U) x ∂μ
  apply sub_eq_zero.mp
  rw [← integral_sub (annular_integrable μ p _) (annular_integrable μ p _)]
  simp_rw [annulus_cancel p h k hf hg he hd hf0 hg0]
  rw [integral_sub (trace_prod_integrable μ hf hg hf') hi]
  exact sub_eq_zero.mpr (compact_trace_ibp μ hf hg hf').symm

theorem spherical_harmonic_separation_proved : SphericalHarmonicSeparation E := by
  intro F hF
  have hex : ∃ p, F p ≠ 0 := by
    by_contra! h
    exact hF (ContinuousMap.ext h)
  obtain ⟨p,_⟩ := hex
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  exact separation_of_angular_symmetry (annularFunctional Measure.addHaar p)
    (annular_positive Measure.addHaar p) (annular_symmetry Measure.addHaar p) F hF
end P21481
