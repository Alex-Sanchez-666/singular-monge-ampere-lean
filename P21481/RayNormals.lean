import P21481.RayImage
import P21481.NormalCollapse
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}


theorem missingRay_span (e : E) :
    Submodule.span ℝ (missingRay e) = Submodule.span ℝ {e} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,_,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton e))
  refine Submodule.span_le.mpr ?_
  intro x hx
  rw [mem_singleton_iff] at hx
  subst x
  have h : -e ∈ missingRay e := ⟨-1,by norm_num,by simp⟩
  simpa using (Submodule.span ℝ (missingRay e)).neg_mem (Submodule.subset_span h)

theorem rayDomain_normals {a : ℕ} (ha : 0 < a) (he : ‖e‖ = 1) :
    outerNormals (rayDomain e a) 0 = missingRay e := by
  ext x
  constructor
  · intro hn
    let t := (‖x‖+1)⁻¹
    have ht : 0 < t := by unfold t; positivity
    have hb : t • x ∈ ball (0:E) 1 := by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.le]
      unfold t
      rw [inv_mul_lt_iff₀ (by positivity)]
      linarith
    by_contra h
    have hx : t • x ∉ missingRay e := by
      rintro ⟨r,hr,hr'⟩
      apply h
      refine ⟨t⁻¹*r,mul_nonpos_of_nonneg_of_nonpos (by positivity) hr,?_⟩
      rw [← smul_smul,← hr',inv_smul_smul₀ ht.ne']
    obtain ⟨z,hz,hf⟩ := (show t • x ∈ rayF e a '' rayDomain e a by
      rw [rayF_image ha he]; exact ⟨hb,hx⟩)
    have hp := (show 0 < rayH e a z from rayMono_pos hz.1 _ _).trans (rayF_positive a hz.1)
    rw [hf,real_inner_smul_left] at hp
    have hle := hn z hz
    rw [sub_zero] at hle
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos ht.le hle)
  rintro ⟨r,hr,rfl⟩ z hz
  rw [sub_zero,real_inner_smul_left]
  exact mul_nonpos_of_nonpos_of_nonneg hr hz.1.le
end P21481
