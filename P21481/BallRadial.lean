import P21481.SupportConjugate
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}


noncomputable def ballRank (n : ℕ) (y : E) := ‖y‖^n • y
noncomputable def ballInverse (n : ℕ) (y : E) := ‖y‖^(n+2) / ((n:ℝ)+2)

theorem ballRank_norm (n : ℕ) (y : E) : ‖ballRank n y‖ = ‖y‖^(n+1) := by
  rw [ballRank,norm_smul,Real.norm_of_nonneg (by positivity),pow_succ]

theorem ballRank_injective (n : ℕ) : Function.Injective (ballRank (E:=E) n) := by
  intro x y h
  have e := congrArg norm h
  rw [ballRank_norm,ballRank_norm] at e
  have eq := (pow_left_inj₀ (norm_nonneg x) (norm_nonneg y) (Nat.succ_ne_zero n)).mp e
  by_cases hy : y = 0
  · simp [hy] at eq
    exact eq.trans hy.symm
  unfold ballRank at h
  rw [eq] at h
  exact smul_right_injective E (pow_ne_zero n (norm_ne_zero_iff.mpr hy)) h

theorem ballRank_maps (n : ℕ) : MapsTo (ballRank n) (ball (0:E) 1) (ball 0 1) := by
  intro x hx
  rw [mem_ball_zero_iff,ballRank_norm]
  exact pow_lt_one₀ (norm_nonneg x) (mem_ball_zero_iff.mp hx) (Nat.succ_ne_zero n)

theorem ballRank_image (n : ℕ) : ballRank n '' ball (0:E) 1 = ball 0 1 := by
  refine Subset.antisymm (ballRank_maps n).image_subset ?_
  intro x hx
  by_cases h : x = 0
  · exact ⟨0,mem_ball_self one_pos,by simp [h,ballRank]⟩
  let t := ‖x‖ ^ ((↑(n+1):ℝ)⁻¹)
  have ht : 0 < t := by unfold t; positivity
  have he : t^(n+1) = ‖x‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) (Nat.succ_ne_zero n)
  have hl : t < 1 := by
    by_contra! hh
    exact (mem_ball_zero_iff.mp hx).not_ge (he ▸ one_le_pow₀ (n:=n+1) hh)
  let w := t • (‖x‖⁻¹ • x)
  have hw : ‖w‖ = t := by
    simp [w,norm_smul,Real.norm_of_nonneg ht.le,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  refine ⟨w,mem_ball_zero_iff.mpr (hw ▸ hl),?_⟩
  rw [ballRank,hw]
  unfold w
  rw [smul_smul,← pow_succ,he,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
end P21481
