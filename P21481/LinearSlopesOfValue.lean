import P21481.EntireDilation
import P21481.TangentModel
import P21481.SphereSlopesOfValue
import P21481.ReplacementLemma
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem linear_slopes_of_value (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E) (hd : 1 < Module.finrank ℝ E)
    {K : ℝ} (hK : 0 < K) :
    let d := Module.finrank ℝ E
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e, ∀ u : EntirePotential μ, u.Pinched ε →
    (∀ z : E, z ≠ 0 → |u.f z - W z| / ‖z‖^(1+(d:ℝ)⁻¹) ≤ K*ε) →
    ∀ x : E, x ≠ 0 → ∀ p ∈ slopes univ u.f x,
      |u.f x - W x| / ‖x‖^(1+(d:ℝ)⁻¹) + ‖p-gradient W x‖ / ‖x‖^((d:ℝ)⁻¹) ≤ C*ε := by
  intro d W
  have hd' : 0 < d := by unfold d; omega
  let κ := 1+(d:ℝ)⁻¹
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨e,he,L,hL,h⟩ := sphere_slopes_of_value μ dir cmp reg sch hd
    (K := K*(2:ℝ)^κ) (by positivity)
  refine ⟨e,he,K+L,by positivity,?_⟩
  intro ε hε u hu hv x hx p hp
  let r := ‖x‖^((d:ℝ)⁻¹)
  have hr : 0 < r := by unfold r; positivity
  have heq : r^d = ‖x‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hd'.ne'
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hxy : (r^d) • y = x := by rw [heq]; exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x
  obtain ⟨v,hv',hvs⟩ := entire_dilation μ hu hr
  have hf (z : E) (hz : z ∈ ball y (1/4)) : |v.f z - W z| ≤ K*2^κ*ε := by
    have hn := sphere_annular_ball hy z hz
    have hz' := norm_pos_iff.mp (lt_trans (by norm_num) hn.1)
    have hh := hv _ (smul_ne_zero (pow_ne_zero d hr.ne') hz')
    rw [critical_scale hd' hr] at hh
    have hpow : 0 < ‖z‖^κ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz') _
    have hbound := (div_le_iff₀ (mul_pos (mul_pos (pow_pos hr _) hr) hpow)).mp hh
    have hW : W z = W ((r^d) • z) / (r^d*r) :=
      congrFun (tangent_model hd' hr (μ.real (ball (0:E) 1))).symm z
    rw [hvs,hW]
    change |u.f ((r^d) • z) / (r^d*r) - _| ≤ _
    rw [← sub_div,abs_div,abs_of_pos (mul_pos (pow_pos hr d) hr),div_le_iff₀ (by positivity)]
    refine hbound.trans ?_
    have h0 := hε.1
    have ht := Real.rpow_le_rpow (norm_nonneg _) hn.2.le hk.le
    linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ K*ε*(r^d*r) by positivity)]
  have hq : r⁻¹ • p ∈ slopes univ v.f y := by
    rw [hvs]
    apply (tangent_slope_iff (D := univ) (d := d) hr).mpr
    rwa [smul_inv_smul₀ hr.ne',hxy]
  have hs : ‖r⁻¹ • p - gradient W y‖ ≤ L*ε := h ε hε v hv' y hy hf _ hq
  have hy' : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; norm_num)
  have hw : gradient W x = r • gradient W y :=
    by
      have ht := tangent_model_gradient hd' hr (inv_pos.mp (ball_density_pos μ)) hy'
      rw [hxy] at ht
      exact ht
  rw [add_mul,hw]
  apply add_le_add (hv x hx)
  rw [← show r = ‖x‖^((d:ℝ)⁻¹) from rfl,div_le_iff₀ hr]
  have hh := mul_le_mul_of_nonneg_left hs hr.le
  have he' := norm_smul r (r⁻¹ • p - gradient W y)
  rw [smul_sub,smul_inv_smul₀ hr.ne',Real.norm_of_nonneg hr.le] at he'
  rw [he',mul_comm (L*ε)]
  exact hh

end P21481
