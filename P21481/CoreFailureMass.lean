import P21481.CoreFailureBall
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def coreRanks (L : E ≃ₗ[ℝ] E) (t δ : ℝ) (z : E) : Set E :=
  {w | ‖LinearMap.adjoint L.toLinearMap w‖ ≤ t*(4/δ) ∧ t/2 < ⟪z,w⟫}

theorem core_failure_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    (u : EntirePotential μ) {ε : ℝ} (hp : u.Pinched ε)
    (L : E ≃ₗ[ℝ] E) {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ) (z : E)
    (hb : closedBall (L.symm z) δ ⊆ L ⁻¹' sectionAt univ u.f (2*t))
    (hz : z ∉ sectionAt univ u.f t) :
    ENNReal.ofReal (volumeFactor L) * μ (ball (0:E) (δ/16)) ≤
      ENNReal.ofReal (1+ε) * singularRadialMeasure μ (coreRanks L t δ z) := by
  obtain ⟨T,_,hpair,_,_⟩ := paired_coordinates L ht one_pos
  let f := fun x => u.f (T x) / t
  have hf : ConvexOn ℝ univ f := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ b d h₁ h₂ he
    unfold f
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_div_assoc,
      ← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (u.convex.2 (mem_univ _) (mem_univ _) h₁ h₂ he) ht.le
  have hs (v : ℝ) : sectionAt univ f v = L ⁻¹' sectionAt univ u.f (t*v) := by
    simpa only [preimage_univ] using sectionAt_coord_change T L ht hpair univ u.f v
  have h₁ : L.symm z ∉ sectionAt univ f 1 := by
    rwa [hs,mul_one,mem_preimage,L.apply_symm_apply]
  have h₂ : closedBall (L.symm z) δ ⊆ sectionAt univ f 2 := by rwa [hs,mul_comm t]
  let G := {x : E | ‖x‖ ≤ 4/δ ∧ 1/2 < ⟪L.symm z,x⟫}
  have hball : ball (L.symm z) (δ/16) ⊆ slopeImage univ f G :=
    core_failure_ball hf (fun x => div_nonneg (u.nonneg _) ht.le) (by simp [f,u.zero]) hd h₂ h₁
  have hsub : T '' G ⊆ coreRanks L t δ z := by
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    have he : LinearMap.adjoint L.toLinearMap (T x) = t • x := by
      apply ext_inner_left ℝ
      intro y
      rw [LinearMap.adjoint_inner_right,real_inner_smul_right]
      exact hpair x y
    constructor
    · rw [he,norm_smul,Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left hx ht.le
    have h := hpair x (L.symm z)
    rw [L.apply_symm_apply] at h
    rw [h]
    linarith [mul_lt_mul_of_pos_left hx' ht]
  have hlin : Continuous (fun w : E => ⟪z,w⟫) := continuous_const.inner continuous_id
  have hm : MeasurableSet (coreRanks L t δ z) :=
    (measurableSet_le (LinearMap.adjoint L.toLinearMap).continuous_of_finiteDimensional.norm.measurable measurable_const).inter
      (measurableSet_lt measurable_const hlin.measurable)
  have h := measure_mono (μ:=μ) hball
  rw [μ.addHaar_ball_center] at h
  refine (mul_le_mul_of_nonneg_left h bot_le).trans ?_
  have he := slope_volume_transform μ T L ht hpair univ G u.f
  rw [preimage_univ] at he
  rw [show ENNReal.ofReal (volumeFactor L) * μ (slopeImage univ f G) = _ from he.symm]
  have hmono : slopeImage univ u.f (T '' G) ⊆ slopeImage univ u.f (coreRanks L t δ z) := by
    rintro _ ⟨x,hx,hx'⟩
    exact ⟨x,hsub hx,hx'⟩
  refine (measure_mono hmono).trans ?_
  rw [← u.mass _ hm]
  exact (hp _ hm).2

end P21481
