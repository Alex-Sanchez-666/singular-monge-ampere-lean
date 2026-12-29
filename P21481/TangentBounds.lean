import P21481.TangentScale
import P21481.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem tangent_eventually {d : ℕ} (hd : 0 < d) {A : Set E} (hk : IsCompact A)
    {S : Set E} (hs : S ∈ 𝓝 (0:E)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ A, (r^d) • x ∈ S := by
  obtain ⟨M,hM,H⟩ := hk.isBounded.exists_pos_norm_le
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hs
  have ht : Tendsto (fun r : ℝ => r^d * M) (𝓝[>] 0) (𝓝 0) := by
    simpa [hd.ne'] using ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow d).mul_const M
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hδ)] with r hr hr'
  have hr0 : 0 < r := hr
  intro x hx
  apply h
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r^d)]
  exact (mul_le_mul_of_nonneg_left (H x hx) (by positivity)).trans_lt hr'

theorem tangent_local_bounds {d : ℕ} (hd : 0 < d) (ho : IsOpen D) (h0 : (0:E) ∈ D)
    (hc : ConvexOn ℝ D u) {L : ℝ} (hL : 0 < L)
    (hs : ∀ᶠ x in 𝓝 (0:E), ∀ p ∈ slopes D u x, ‖p‖ ≤ L*‖x‖^(1/(d:ℝ)))
    {A : Set E} (hk : IsCompact A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ A,
      z ∈ tangentDomain d r D ∧
      (slopes (tangentDomain d r D) (tangentScale d r u) z).Nonempty ∧
      ∀ p ∈ slopes (tangentDomain d r D) (tangentScale d r u) z, ‖p‖ ≤ M := by
  obtain ⟨B,hB,H⟩ := hk.isBounded.exists_pos_norm_le
  refine ⟨L*B^(1/(d:ℝ)),by positivity,?_⟩
  have ht := tangent_eventually hd hk (inter_mem (ho.mem_nhds h0) hs)
  filter_upwards [self_mem_nhdsWithin,ht] with r hr h
  have hr0 : 0 < r := hr
  intro z hz
  obtain ⟨hin,hbound⟩ := h z hz
  obtain ⟨p,hp⟩ := slopes_nonempty ho hc hin
  refine ⟨hin,⟨r⁻¹ • p,(tangent_slope_iff hr0).mpr (by rwa [smul_inv_smul₀ hr0.ne'])⟩,?_⟩
  intro q hq
  have hh := hbound _ ((tangent_slope_iff hr0).mp hq)
  have he : (d:ℝ)*(1/(d:ℝ)) = 1 := by
    have : (d:ℝ) ≠ 0 := by positivity
    field_simp
  rw [norm_smul,Real.norm_of_nonneg hr0.le,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r^d),
    Real.mul_rpow (by positivity) (norm_nonneg _),← Real.rpow_natCast_mul hr0.le,he,Real.rpow_one] at hh
  apply (mul_le_mul_iff_right₀ hr0).mp
  rw [mul_left_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (H z hz) (by positivity)) hL.le) hr0.le)
end P21481
