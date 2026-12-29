import P21481.VolumeFactor
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def fitsBall (K : Set E) (p : E × (E →L[ℝ] E)) : Prop :=
  ∀ z : E, ‖z‖ ≤ 1 → p.1 + p.2 z ∈ K

theorem compact_fitsBall {K : Set E} (hk : IsCompact K) :
    IsCompact {p | fitsBall K p} := by
  obtain ⟨R,hR,hr⟩ := hk.isBounded.subset_closedBall_lt 0 (0:E)
  have hc : IsClosed {p | fitsBall K p} := by
    simp only [fitsBall,ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      hk.isClosed.preimage (show Continuous (fun p : E × (E →L[ℝ] E) => p.1+p.2 z) by fun_prop)
  apply (isCompact_closedBall (0 : E × (E →L[ℝ] E)) (2*R)).of_isClosed_subset hc
  intro p hp
  change fitsBall K p at hp
  have h0 : ‖p.1‖ ≤ R := by simpa using hr (hp 0 (by simp))
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  refine max_le (by linarith) (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_)
  intro z hz
  have h1 : ‖p.1+p.2 z‖ ≤ R := by simpa using hr (hp z hz.le)
  have h2 := norm_sub_le (p.1+p.2 z) p.1
  rw [add_sub_cancel_left] at h2
  linarith

theorem max_inscribed_map {K : Set E} (hk : IsCompact K) {c : E} {r : ℝ}
    (hr : 0 < r) (hb : closedBall c r ⊆ K) :
    ∃ a : E, ∃ L : E ≃ₗ[ℝ] E, (∀ z : E, ‖z‖ ≤ 1 → a + L z ∈ K) ∧
      ∀ b : E, ∀ F : E →ₗ[ℝ] E, (∀ z : E, ‖z‖ ≤ 1 → b + F z ∈ K) →
        |LinearMap.det F| ≤ volumeFactor L := by
  let p : E × (E →L[ℝ] E) := (c,r • ContinuousLinearMap.id ℝ E)
  have hp : fitsBall K p := by
    intro z hz
    apply hb
    change c + r • z ∈ closedBall c r
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hz
  let f := fun p : E × (E →L[ℝ] E) => |p.2.det|
  have hf : Continuous f := (ContinuousLinearMap.continuous_det.comp continuous_snd).abs
  obtain ⟨q,hq,H⟩ := (compact_fitsBall hk).exists_isMaxOn ⟨p,hp⟩ hf.continuousOn
  have hpos : 0 < f p := by
    change 0 < |LinearMap.det (r • (LinearMap.id : E →ₗ[ℝ] E))|
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
    positivity
  have hn : LinearMap.det q.2.toLinearMap ≠ 0 := abs_pos.mp (hpos.trans_le (H hp))
  refine ⟨q.1,q.2.toLinearMap.equivOfDetNeZero hn,hq,?_⟩
  intro b F hF
  exact H (show fitsBall K (b,F.toContinuousLinearMap) from hF)
end P21481
