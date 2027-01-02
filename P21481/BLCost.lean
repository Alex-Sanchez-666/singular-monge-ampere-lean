import P21481.PLCompare
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E] {R t : ℝ} {F g : E → ℝ}

noncomputable def blGap (F g : E → ℝ) (t : ℝ) (x v : E) : ℝ :=
  t * (g (x+v) - g (x-v)) - (F (x+v) + F (x-v) - 2*F x)

noncomputable def blCost (F g : E → ℝ) (R t : ℝ) (x : E) : ℝ :=
  sSup (blGap F g t x '' closedBall (0:E) R) / t^2

theorem bl_cost_continuous (hF : Continuous F) (hg : Continuous g) (R t : ℝ) :
    Continuous (blCost F g R t) := by
  have h : Continuous (fun z : E × E => blGap F g t z.1 z.2) := by unfold blGap; fun_prop
  exact ((isCompact_closedBall (0:E) R).continuous_sSup (f:=blGap F g t) h).div_const _

theorem bl_cost_max (hF : Continuous F) (hg : Continuous g) (hR : 0 < R)
    (t : ℝ) (x : E) :
    ∃ v : E, ‖v‖ ≤ R ∧ blCost F g R t x = blGap F g t x v / t^2 ∧
      0 ≤ blGap F g t x v ∧ ∀ w, ‖w‖ ≤ R → blGap F g t x w ≤ blGap F g t x v := by
  have hc : Continuous (blGap F g t x) := by unfold blGap; fun_prop
  have hz : (0:E) ∈ closedBall 0 R := mem_closedBall_self hR.le
  obtain ⟨v,hv,hm⟩ := (isCompact_closedBall (0:E) R).exists_isMaxOn ⟨0,hz⟩ hc.continuousOn
  have he : IsGreatest (blGap F g t x '' closedBall (0:E) R) (blGap F g t x v) :=
    ⟨⟨v,hv,rfl⟩,by rintro _ ⟨w,hw,rfl⟩; exact hm hw⟩
  refine ⟨v,mem_closedBall_zero_iff.mp hv,?_,?_,fun w hw => hm (mem_closedBall_zero_iff.mpr hw)⟩
  · rw [blCost,he.csSup_eq]
  have h0 : blGap F g t x 0 = 0 := by simp [blGap]; ring
  exact h0 ▸ hm hz

theorem bl_cost_midpoint (hF : Continuous F) (hg : Continuous g) (hR : 0 < R)
    (ht : 0 < t) (x : E) (hx : x ∈ ball (0:E) R) (y : E) (hy : y ∈ ball (0:E) R) :
    let z := (1/2:ℝ) • x + (1/2:ℝ) • y
    t*(g x - g y) - (F x + F y - 2*F z) ≤ t^2*blCost F g R t z := by
  intro z
  obtain ⟨v,_,he,_,hm⟩ := bl_cost_max hF hg hR t z
  let w := (1/2:ℝ) • x - (1/2:ℝ) • y
  have hw : ‖w‖ ≤ R := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [mem_ball_zero_iff.mp hx,mem_ball_zero_iff.mp hy]
  rw [he,mul_div_cancel₀ _ (pow_ne_zero _ ht.ne')]
  have h := hm w hw
  unfold blGap at h
  rw [show z+w=x by unfold z w; module,show z-w=y by unfold z w; module] at h
  exact h

end P21481
