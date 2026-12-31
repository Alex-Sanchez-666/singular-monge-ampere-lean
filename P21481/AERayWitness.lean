import P21481.InverseHessiansAE
import P21481.SingularPolar
import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
open scoped ENNReal

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem ae_ray_witness (μ : Measure E) [μ.IsAddHaarMeasure]
    {P : E → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, ∃ r : ℝ, 0 < r ∧ P (r • (θ:E)) := by
  obtain ⟨N,hsub,hN,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have ha : singularRadialMeasure μ ≪ μ := withDensity_absolutelyContinuous _ _
  have hzero := ha hz
  rw [← lintegral_indicator_one hN,singular_polar_integral μ _ (measurable_one.indicator hN)] at hzero
  have hc : 0 < sphereFactor μ := ENNReal.ofReal_pos.mpr (density_constant_pos μ)
  have hi := (mul_eq_zero.mp hzero).resolve_left hc.ne'
  have hf : Measurable (N.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hN
  have he : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere,
      (∫⁻ r in Ioi (0:ℝ), N.indicator (1 : E → ℝ≥0∞) (r • (θ:E))) = 0 :=
    (lintegral_eq_zero_iff (by fun_prop)).mp hi
  filter_upwards [he] with θ hθ
  by_contra! hn
  have hh : ∫⁻ r in Ioi (0:ℝ), N.indicator (1 : E → ℝ≥0∞) (r • (θ:E)) =
      ∫⁻ _ in Ioi (0:ℝ), (1:ℝ≥0∞) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    exact indicator_of_mem (hsub (show r • (θ:E) ∈ {x | ¬ P x} from hn r hr)) _
  rw [hh] at hθ
  simp at hθ

end P21481
