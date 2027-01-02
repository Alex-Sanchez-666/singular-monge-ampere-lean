import P21481.SchauderKernelPair
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The two remaining local estimates involve a single constant operator.
The forcing term is bounded only on the ball being averaged. -/
def SchauderFrozenIBP : Prop :=
  ∀ a K N : ℝ, 0 < a → 0 < K → 0 < N → ∃ C > (0:ℝ),
    ∀ (L : (E →L[ℝ] E) →L[ℝ] ℝ) (B : E →L[ℝ] E),
    ‖L‖ ≤ K → (∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫) → (∀ v, ‖B v‖ ≤ ‖v‖ / a) →
    L B = (Module.finrank ℝ E : ℝ) →
    (∀ v, L (schRank (B v) (B v)) = ⟪B v,v⟫ ∧
      ‖v‖ ^ 2 ≤ schQuad (K^2/a) B v ∧ ⟪B v,v⟫ ≤ ‖v‖ ^ 2 / a) →
    ∀ (x : E) (r : ℝ), 0 < r → ∀ (u : E → ℝ) (J : ℝ), 0 ≤ J →
    (∀ w ∈ closedBall x r, ContDiffAt ℝ 2 u w ∧ |u w| ≤ J) →
    let H := fderiv ℝ (gradient u)
    let F := fun t => ∫ w, schDilation μ (schProfile (K^2/a) B) x t w • H w ∂μ
    r^2 * ‖F r‖ ≤ C * J ∧
    ∀ M ≥ (0:ℝ), (∀ w ∈ closedBall x r, |L (H w)| ≤ N * Real.sqrt r * M) →
      ∃ v, HasDerivAt F v r ∧ ‖v‖ ≤ (C*M/2) / Real.sqrt r

theorem schKernel_of_frozen (h : SchauderFrozenIBP μ) : SchauderKernelEstimates μ := by
  intro a K N ha hk hn
  obtain ⟨C,hC,hf⟩ := h a K N ha hk hn
  obtain ⟨D,hD,hp⟩ := schKernel_pair μ ha hk hn
  refine ⟨C+D,by positivity,?_⟩
  intro u L J hJ hu
  obtain ⟨B,hb⟩ := schKernel_family μ ha hk (L:=L) (fun x hx =>
    ⟨(hu x hx).2.2.2.1,(hu x hx).2.2.2.2.1⟩)
  refine ⟨fun x => schDilation μ (schProfile (K^2/a) (B x)) x,?_,?_⟩
  · intro x hx r hr hs
    have hx' : x ∈ ball (0:E) 1 := ball_subset_ball (by norm_num : (7/8:ℝ) ≤ 1) hx
    have hw : closedBall x r ⊆ ball (0:E) 1 := by
      intro w hw
      rw [mem_ball,dist_zero_right] at hx ⊢
      rw [mem_closedBall,dist_eq_norm] at hw
      linarith [norm_sub_norm_le w x]
    obtain ⟨_,_,hsym,hbound,ht,hq,hi⟩ := hb x hx'
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hi r hr (fderiv ℝ (gradient u)) (fun w hmem =>
      ((gradient_c_one (hu w (hw hmem)).1).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt)
    obtain ⟨hu₁,hu₂⟩ := hf (L x) (B x) (hu x hx').2.2.2.1 hsym hbound ht hq x r hr u J hJ
      (fun w hmem => ⟨(hu w (hw hmem)).1,(hu w (hw hmem)).2.1⟩)
    refine ⟨h₁,h₂,h₃,h₄,h₅,hu₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ),?_⟩
    intro M hM hH
    obtain ⟨v,hd,hv⟩ := hu₂ M hM (fun w hmem =>
      schauder_frozen_error (L:=L) (H:=fderiv ℝ (gradient u)) hn.le
        ((hu x hx').2.2.2.2.2 w (hw hmem)) (hu w (hw hmem)).2.2.1 (hH w hmem) hmem)
    exact ⟨v,hd,hv.trans (by gcongr; linarith)⟩
  · have he := hp L B (fun x hx => (hu x hx).2.2.2.2.2) (by
      intro x hx
      obtain ⟨h₁,h₂,_,h₃,_,hq,_⟩ := hb x hx
      exact ⟨h₁,h₂,h₃,fun v => (hq v).2.1,fun v => (hq v).2.2⟩)
    intro p hp' z r hr hs hz
    exact (he p hp' z r hr hs hz).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end P21481
