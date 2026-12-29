import P21481.SphereLower
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem inverse_slope_scale (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (hd3 : d ≤ 3) (he : Module.finrank ℝ E = d)
    (ho : IsOpen D) (h0 : (0:E) ∈ D) (hc : ConvexOn ℝ D u)
    (hma : ComparableMA μ D u) {m : E} (hm : m ∈ slopes D u 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x in 𝓝 (0:E), ∀ y ∈ slopes D u x,
      c*‖x‖^(1/(d:ℝ)) ≤ ‖y-m‖ ∧ ‖y-m‖ ≤ C*‖x‖^(1/(d:ℝ)) := by
  obtain ⟨m',L,_,_,hL,_,_,_,hlocal,_⟩ := local_regularity μ hd he D u ho h0 hc hma
  have hp : (1:ℝ)/(d:ℝ) ≠ 0 := by positivity
  have heq : m = m' := by
    have h := hlocal.self_of_nhds.2.2 m hm
    rw [norm_zero,Real.zero_rpow hp,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  subst m'
  have hs : ∀ᶠ x in 𝓝 (0:E), ∀ p ∈ slopes D (normalized u m) x, ‖p‖ ≤ L*‖x‖^(1/(d:ℝ)) := by
    filter_upwards [hlocal] with x hx
    intro p h
    simpa using hx.2.2 (p+m) ((slope_normalized_iff D u m x p).mp h)
  obtain ⟨c,δ,hc0,hδ,H⟩ := low_dimension_sphere_lower μ hd hd3 he ho h0
    (normalized_convex hc m) (normalized_zero u _) (normalized_nonneg hm)
    (comparable_normalized hma m) hL hs
  have ht : Tendsto (fun x : E => ‖x‖^(1/(d:ℝ))) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun x : E => ‖x‖^(1/(d:ℝ))) :=
      continuous_norm.rpow_const (fun _ => Or.inr (by positivity))
    simpa only [norm_zero,Real.zero_rpow hp] using (h.tendsto 0)
  refine ⟨c,L,hc0,hL,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hδ),ho.mem_nhds h0,hlocal] with x hδx hx hx'
  intro y hy
  refine ⟨?_,hx'.2.2 y hy⟩
  by_cases hz : x = 0
  · rw [hz,norm_zero,Real.zero_rpow hp,mul_zero]
    exact norm_nonneg _
  let w := ‖x‖⁻¹ • x
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hpow : (‖x‖^(1/(d:ℝ)))^d • w = x := by
    rw [one_div,Real.rpow_inv_natCast_pow (norm_nonneg _) (NeZero.ne d)]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _
  refine H _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _) hδx w hw (by rwa [hpow]) _ ?_
  rwa [hpow,slope_normalized_iff,sub_add_cancel]
end P21481
