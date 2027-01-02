import P21481.C2HessianForm
import P21481.UniformHessian
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open scoped NNReal
variable {F g : E → ℝ} {x : E} {R m : ℝ}

theorem bl_hessian_min (hf : ContDiff ℝ 2 F)
    (hp : ∀ x v, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient F) x v,v⟫) (R : ℝ) :
    ∃ m > (0:ℝ), ∀ x ∈ closedBall (0:E) R, ∀ v, m*‖v‖^2 ≤ lineSecond F x v := by
  let S := closedBall (0:E) R ×ˢ sphere (0:E) 1
  let H := fun p : E × E => lineSecond F p.1 p.2
  have hc : Continuous H := by
    have h := ((hf.fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuous
    exact (((h.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  have hk : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hmin : ∃ m > (0:ℝ), ∀ p ∈ S, m ≤ H p := by
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨p,hp',hl⟩ := hk.exists_isMinOn h hc.continuousOn
    refine ⟨H p,?_,fun _ hq => hl hq⟩
    unfold H
    rw [← (c2_hessian_form (hf.contDiffAt (x:=p.1))).2]
    apply hp
    have hn := mem_sphere_zero_iff_norm.mp hp'.2
    intro he
    simp [he] at hn
  obtain ⟨m,hm,h⟩ := hmin
  refine ⟨m,hm,?_⟩
  intro x hx v
  by_cases hv : v = 0
  · simp [hv,lineSecond]
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hl : m ≤ lineSecond F x u := h (x,u) ⟨hx,mem_sphere_zero_iff_norm.mpr hu⟩
  have he : lineSecond F x v = lineSecond F x u * ‖v‖^2 := by
    have h1 : ‖v‖ • u = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
    calc
      _ = lineSecond F x (‖v‖ • u) := by rw [h1]
      _ = _ := by simp [lineSecond]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
end P21481
