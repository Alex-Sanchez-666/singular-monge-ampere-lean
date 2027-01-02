import P21481.SectionPointElliptic
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


theorem section_limit_elliptic {S : ℕ → Set E} {w : ℕ → E → ℝ}
    {P : E →L[ℝ] E} {k : ℝ} (hk : 0 < k)
    (hw : ∀ᶠ i in atTop, FrozenSectionModel μ (S i) (w i) k ∧ x ∈ S i ∧
      ContDiffAt ℝ 2 (w i) x)
    (ht : Tendsto (fun i => fderiv ℝ (gradient (w i)) x) atTop (𝓝 P)) :
    P.det = k ∧ P.IsSymmetric ∧
    ∀ y, k / (‖P‖+1)^(Module.finrank ℝ E - 1) * ‖y‖^2 ≤ ⟪P y,y⟫ := by
  let J := fun i => fderiv ℝ (gradient (w i)) x
  have he : ∀ᶠ i in atTop, (J i).det = k ∧ (J i).IsSymmetric ∧
      ∀ y, k / (‖P‖+1)^(Module.finrank ℝ E - 1) * ‖y‖^2 ≤ ⟪J i y,y⟫ := by
    filter_upwards [hw,ht.norm.eventually (gt_mem_nhds (by linarith : ‖P‖ < ‖P‖+1))]
      with i hi hb
    obtain ⟨hd,hs,hq⟩ := section_point_elliptic μ hi.1 hi.2.1 hi.2.2 hk le_rfl
      (by positivity : 0 < ‖P‖+1) hb.le
    exact ⟨hd,hs,fun y => (hq y).1⟩
  have ha (y : E) : Tendsto (fun i => J i y) atTop (𝓝 (P y)) := by
    have hc : Continuous (fun L : E →L[ℝ] E => L y) := by fun_prop
    exact (hc.tendsto _).comp ht
  refine ⟨tendsto_nhds_unique (ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp ht)
    (tendsto_const_nhds.congr' (he.mono fun _ hi => hi.1.symm)),?_,?_⟩
  · intro y z
    apply tendsto_nhds_unique ((ha y).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=z)))
    exact ((tendsto_const_nhds (x:=y)).inner (𝕜:=ℝ) (ha z)).congr'
      (he.mono fun _ hi => (hi.2.1 y z).symm)
  intro y
  exact ge_of_tendsto ((ha y).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=y)))
    (he.mono fun _ hi => hi.2.2 y)
end P21481
