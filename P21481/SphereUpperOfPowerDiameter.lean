import P21481.ChartSmallBound
import P21481.ScaledSphereMaximizer
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem sphere_upper_of_power_diameter [Nontrivial E]
    {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x) (hz : f 0 = 0)
    {k : ℕ} (hk : 0 < k) {C : ℝ} (hC : 0 < C)
    (hd : ∀ᶠ t in atTop, diam (sectionAt univ f t)^(k+1) ≤ C*t) :
    ∃ b > (0:ℝ), ∀ᶠ R : ℝ in atTop, sphereMaximum f R ≤ b*R^(1+1/(k:ℝ)) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let b := C^(1/(k:ℝ))
  have hb : 0 < b := by unfold b; positivity
  have he : b^k = C := by
    unfold b
    rw [← Real.rpow_mul_natCast hC.le,one_div_mul_cancel hk'.ne',Real.rpow_one]
  let q := 1+1/(k:ℝ)
  have ht : Tendsto (fun R : ℝ => R^q*b) atTop atTop :=
    (tendsto_rpow_atTop (by unfold q; positivity : 0 < q)).atTop_mul_const hb
  refine ⟨b,hb,?_⟩
  filter_upwards [eventually_gt_atTop 0,ht.eventually hd] with R hr h
  let t := R^q*b
  have ht' : 0 < t := by unfold t; positivity
  have hp : t^k = R^(k+1)*C := by
    unfold t
    rw [mul_pow,he,← Real.rpow_mul_natCast hr.le,
      show q*(k:ℝ) = ((k+1:ℕ):ℝ) by unfold q; push_cast; field_simp,Real.rpow_natCast]
  obtain ⟨x,hx,hm⟩ := scaled_sphere_maximizer (continuousOn_univ.mp
    (hc.continuousOn isOpen_univ)) R
  have hu : diam (sectionAt univ f t) * ‖R • x‖ ≤ t := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,hx,mul_one]
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) ht'.le
    rw [mul_pow,pow_succ t,hp]
    exact (mul_le_mul_of_nonneg_right h (pow_nonneg hr.le _)).trans_eq (by change C*t * R^(k+1) = R^(k+1)*C*t; ring)
  have hle := (chart_small_bound hc hn hz ht' hu).2
  rw [div_le_iff₀ ht',one_mul,hm hr] at hle
  exact hle.trans_eq (mul_comm _ _)

end P21481
