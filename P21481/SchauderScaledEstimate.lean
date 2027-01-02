import P21481.SchauderUnit
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y : E} {s : ℝ} {u : E → ℝ}

/-- One choice of constant controls the scaled quantities simultaneously
on every ball, including the half-Hölder oscillation of the Hessian. -/
theorem schauder_scaled_estimate (hm : SchauderUnit E)
    {a K N : ℝ} (ha : 0 < a) (hK : 0 < K) (hN : 0 < N) :
    ∃ C > (0:ℝ), ∀ (x : E) (s : ℝ), 0 < s →
      ∀ (u : E → ℝ) (L : E → (E →L[ℝ] E) →L[ℝ] ℝ), ∀ J ≥ (0:ℝ),
      (∀ y ∈ ball x s, ContDiffAt ℝ 2 u y ∧ |u y| ≤ J ∧
        L y (fderiv ℝ (gradient u) y) = 0 ∧ ‖L y‖ ≤ K ∧
        (∀ v, a*‖v‖^2 ≤ L y ((innerSL ℝ v).smulRight v)) ∧
        ∀ z ∈ ball x s, ‖L y - L z‖ ≤ N * Real.sqrt (‖y-z‖/s)) →
      ∀ y ∈ ball x (s/2), s*‖gradient u y‖ ≤ C*J ∧
        s^2*‖fderiv ℝ (gradient u) y‖ ≤ C*J ∧
        ∀ z ∈ ball x (s/2), s^2*‖fderiv ℝ (gradient u) y - fderiv ℝ (gradient u) z‖ ≤
          C*J * Real.sqrt (‖y-z‖/s) := by
  obtain ⟨C,hC,he⟩ := hm a K N ha hK hN
  refine ⟨C,hC,?_⟩
  intro x s hs u L J hJ hu
  let T := fun z : E => x + s • z
  let v := fun z => u (T z)
  have ht (z : E) (hz : z ∈ ball (0:E) 1) : T z ∈ ball x s := by
    simpa only [T,mul_one] using schauder_ball_scale hs x hz
  have hd (z : E) (hz : z ∈ ball (0:E) 1) :
      fderiv ℝ (gradient v) z = s^2 • fderiv ℝ (gradient u) (T z) := by
    apply schauder_hessian_scale (x:=x) (s:=s) (u:=u)
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hu _ (ht w hw)).1
  have hh := he v (fun z => L (T z)) J hJ (by
    intro z hz
    obtain ⟨hc,hb,hl,hk,hq,hn⟩ := hu _ (ht z hz)
    refine ⟨?_,hb,?_,hk,hq,?_⟩
    · have hT : ContDiffAt ℝ 2 T z := by unfold T; fun_prop
      exact hc.comp z hT
    · rw [hd z hz,map_smul,hl,smul_zero]
    intro w hw
    simpa only [T,schauder_pair_scale hs] using hn _ (ht w hw))
  intro y hy
  obtain ⟨p,hp,rfl⟩ := schauder_half_preimage hs hy
  have hp' := ball_subset_ball (half_le_self zero_le_one) hp
  obtain ⟨hg,hb,hw⟩ := hh p hp
  have hg' : gradient v p = s • gradient u (T p) :=
    schauder_gradient_scale ((hu _ (ht p hp')).1.differentiableAt (by norm_num))
  rw [hg',norm_smul,Real.norm_of_nonneg hs.le] at hg
  rw [hd p hp',norm_smul,Real.norm_of_nonneg (sq_nonneg s)] at hb
  refine ⟨hg,hb,?_⟩
  intro z hz
  obtain ⟨q,hq,rfl⟩ := schauder_half_preimage hs hz
  have h := hw q hq
  rw [hd p hp',hd q (ball_subset_ball (half_le_self zero_le_one) hq),
    ← smul_sub,norm_smul,Real.norm_of_nonneg (sq_nonneg s)] at h
  rw [schauder_pair_scale hs]
  exact h
end P21481
