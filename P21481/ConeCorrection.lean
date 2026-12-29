import P21481.CorrectionSupport
import P21481.ShortLifts
import P21481.ShearEquiv
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ}

structure ConeCorrection (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ)
    (e : E) (b C : ℝ) (K : Set E) where
  A : E →ₗ[ℝ] E
  long : ∀ j : Fin d, j.val < k → A (v j) = 0
  short : ∀ i : Fin d, k ≤ i.val → ∀ x, ⟪v i,A x⟫ = -⟪v i,x⟫
  support : ∀ x, ‖x‖ ≤ 4*b*⟪e,x⟫ → ∀ y ∈ K, ⟪y,A x⟫ ≤ C*⟪e,x⟫
  bound : ∀ x, ‖x‖ ≤ 4*b*⟪e,x⟫ → ‖A x‖ ≤ C*⟪e,x⟫

theorem cone_correction_exists [FiniteDimensional ℝ E] (v : OrthonormalBasis (Fin d) ℝ E)
    {k : ℕ} (hk : k < d) {e : E} (he : e ∈ shortSpace v k) (b : ℝ)
    {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (hi : closedBall (0:E) 1 ⊆ K)
    {M : ℝ} (hm : 0 < M) (hb : ∀ w ∈ shortSpace v k, w ∈ K → ‖w‖ ≤ M) :
    Nonempty (ConeCorrection v k e b (8*b*M*d) K) := by
  let a : Fin d := ⟨k,hk⟩
  obtain ⟨r,s,hr,hs,hr',hs'⟩ := short_lifts v a hK hc (hi (mem_closedBall_self zero_le_one)) hm hb
  let A := shearCorrection v a e b r s
  have H (x : E) (hx : ‖x‖ ≤ 4*b*⟪e,x⟫) (y : E) (hy : y ∈ K) :
      ⟪y,A x⟫ ≤ (8*b*M*d)*⟪e,x⟫ :=
    correction_support v a e hm (hr' y hy) (hs' y hy) hx
  refine ⟨⟨A,correction_long v a he b r s,correction_short v a e b hr hs,H,?_⟩⟩
  intro x hx
  by_cases hz : A x = 0
  · simpa [hz] using H x hx 0 (hi (mem_closedBall_self zero_le_one))
  have hp := norm_pos_iff.mpr hz
  have hy : ‖A x‖⁻¹ • A x ∈ K := by
    apply hi
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_cancel₀ hp.ne']
  have ht := H x hx _ hy
  rwa [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
    inv_mul_cancel₀ hp.ne',one_mul] at ht
end P21481
