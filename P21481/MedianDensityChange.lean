import P21481.MedianVagueLimit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem median_density_change {d : ℕ} (hd : Module.finrank ℝ E = d)
    {p : E → ℝ} (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (m : E) {a : ℝ} (ha : 0 < a) (g : E → ℝ) :
    (∫ y, g ((a^((d:ℝ)⁻¹))⁻¹ • (y-m)) ∂μ.withDensity (fun y => ENNReal.ofReal (p y)))/a =
      ∫ x, p (m + a^((d:ℝ)⁻¹) • x) * g x ∂μ := by
  let s := a^((d:ℝ)⁻¹)
  have hs : 0 < s := by unfold s; positivity
  have hd' : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have hpow : s^Module.finrank ℝ E = a := by
    rw [hd]; exact Real.rpow_inv_natCast_pow ha.le hd'.ne'
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let F := fun y => (ENNReal.ofReal (p y)).toReal • g (s⁻¹ • (y-m))
  change (∫ y, F y ∂μ)/a = _
  rw [← integral_add_left_eq_self m (μ:=μ) (f:=F)]
  have he := μ.integral_comp_inv_smul_of_nonneg
    (fun x => p (m+s • x)*g x) hs.le
  rw [hpow,smul_eq_mul] at he
  apply (div_eq_iff ha.ne').mpr
  rw [mul_comm,← he]
  apply integral_congr_ae
  filter_upwards [(quasiMeasurePreserving_add_left μ m).ae hn] with x hx
  simp only [F,add_sub_cancel_left,ENNReal.toReal_ofReal hx,smul_eq_mul,smul_inv_smul₀ hs.ne']
end P21481
