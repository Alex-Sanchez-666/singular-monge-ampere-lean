import P21481.CoreFailureMass
import P21481.FixedSliceRadius
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def remoteRanks {d : ℕ} {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
    (k : Fin d) (t δ B : ℝ) : Set E :=
  {w | ‖LinearMap.adjoint L.toLinearMap w‖ ≤ t*(4/δ) ∧ t < 8*B*p.l k*‖w‖}

theorem core_of_rank_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (u : EntirePotential μ) {ε : ℝ} (hu : u.Pinched ε)
    {d : ℕ} {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d) (k : Fin d) (V : Submodule ℝ E)
    (hp : dist (longPlane p.w k.val).starProjection V.starProjection ≤ 1/2)
    {t δ B : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (ho : L ⁻¹' sectionAt univ u.f t ⊆ closedBall 0 B)
    (hm : ENNReal.ofReal (1+ε) * singularRadialMeasure μ (remoteRanks p k t δ B) <
      ENNReal.ofReal (volumeFactor L) * μ (ball (0:E) (δ/16))) :
    ∀ z : Vᗮ, closedBall (L.symm z) δ ⊆ L ⁻¹' sectionAt univ u.f (2*t) →
      (z:E) ∈ sectionAt univ u.f t := by
  intro z hb
  by_contra hz
  have h₂ : (z:E) ∈ sectionAt univ u.f (2*t) := by
    have h := hb (mem_closedBall_self hd.le)
    rwa [mem_preimage,L.apply_symm_apply] at h
  have hs := sectionAt_subset_smul (D:=univ) (u:=u.f) (fun x _ => u.nonneg x)
    (by norm_num : (1:ℝ) ≤ 2) (t:=t)
  have hnorm : ‖(z:E)‖ ≤ 2*p.l k*(2*B) := by
    have hmem : L (L.symm z) ∈ Vᗮ := by rw [L.apply_symm_apply]; exact z.property
    have hr := fixed_slice_radius p k V hp hmem
    rw [L.apply_symm_apply] at hr
    apply hr.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (p.pos k).le)
    obtain ⟨y,hy,he⟩ := mem_smul_set.mp (hs h₂)
    rw [← he,map_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (ho
      (show L.symm y ∈ L ⁻¹' sectionAt univ u.f t by rwa [mem_preimage,L.apply_symm_apply]))) (by norm_num)
  have hsub : coreRanks L t δ z ⊆ remoteRanks p k t δ B := by
    rintro w ⟨hw,hw'⟩
    refine ⟨hw,?_⟩
    have h := (real_inner_le_norm (z:E) w).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    linarith
  exact hm.not_ge ((core_failure_mass μ u hu L ht hd z hb hz).trans
    (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le))

end P21481
