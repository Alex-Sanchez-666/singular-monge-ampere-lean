import P21481.PlaneRotationRate
import P21481.PlaneDiameterUpper
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem plane_transverse_section (hd : Module.finrank ℝ E = d) (hd2 : d = 2)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : k.val = 1)
    (hs : AxisSplitting u.f L p k) {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1/4)
    (V : Submodule ℝ E)
    (hv : Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection)) :
    ∃ M > (0:ℝ), ∀ᶠ t : ℝ in atTop, ∀ y ∈ sectionAt univ u.f t,
      ‖y - V.starProjection y‖ ≤ M*t^(3*δ) := by
  obtain ⟨C,hC,hl⟩ := plane_short_length hd hd2 u hu L a hf p k hk hs hδ
  obtain ⟨D,hD,hr⟩ := plane_rotation_rate hd hd2 u hu L a hf p k hk hs hδ hsmall V hv
  have hb := plane_diameter_upper u hu L a hf p k hk hs hδ
  refine ⟨4*C+D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hl,hr,hb] with t ht hlen hrot hdiam
  intro y hy
  have ht0 := zero_lt_one.trans_le ht
  let W := longPlane (p t).w k.val
  have hmem : (L t).symm y ∈ L t ⁻¹' sectionAt univ u.f t := by simpa using hy
  have hnorm := mem_closedBall_zero_iff.mp ((hf t ht0).2 hmem)
  rw [hd,hd2] at hnorm
  norm_num at hnorm
  have h1 : ‖y - W.starProjection y‖ ≤ C*t^(3*δ)*4 := by
    have h := short_component_bound (p t) k ((L t).symm y)
    rw [LinearEquiv.apply_symm_apply] at h
    have he : (p t).l k ≤ C*t^(3*δ) :=
      hlen.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) hC.le)
    exact h.trans (mul_le_mul he hnorm (norm_nonneg _) (by positivity))
  have h0 : (0:E) ∈ sectionAt univ u.f t := by
    intro z _
    rw [inner_zero_left]
    linarith [u.nonneg z]
  have hcomp : IsCompact (sectionAt univ u.f t) := sectionAt_isCompact one_pos ht0.le (subset_univ _)
    ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))
  have hy' : ‖y‖ ≤ t^(1/2+δ) :=
    (by simpa using dist_le_diam_of_mem hcomp.isBounded hy h0 : ‖y‖ ≤ diam (sectionAt univ u.f t)).trans hdiam
  rw [dist_eq_norm] at hrot
  have h2 : ‖W.starProjection y - V.starProjection y‖ ≤ D*t^(3*δ) := by
    apply ((W.starProjection - V.starProjection).le_opNorm y).trans
    refine (mul_le_mul hrot hy' (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_assoc,← Real.rpow_add ht0,show 2*δ-1/2+(1/2+δ) = 3*δ by ring]
  exact (norm_sub_le_norm_sub_add_norm_sub y (W.starProjection y) (V.starProjection y)).trans
    ((add_le_add h1 h2).trans_eq (by ring))
end P21481
