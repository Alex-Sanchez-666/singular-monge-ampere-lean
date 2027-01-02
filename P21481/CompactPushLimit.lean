import P21481.EntireInverseSelector
import P21481.CompactTestBound
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}

/-- On a fixed compact set the gradient of the conjugate selects a maximizer
almost everywhere, including when the maximizer lies on the boundary. -/
theorem compact_inverse_ae {K : Set E} (hk : IsCompact K) (hne : K.Nonempty)
    (hc : ContinuousOn f K) :
    ∀ᵐ y ∂μ, gradient (openConjugate K f) y ∈ K ∧
      y ∈ slopes K f (gradient (openConjugate K f) y) ∧
      ∀ x ∈ K, y ∈ slopes K f x → gradient (openConjugate K f) y = x := by
  have hct (y : E) : ContinuousOn (fun x => ⟪x,y⟫ - f x) K :=
    (continuousOn_id.inner continuousOn_const).sub
      hc
  have hf : FiniteConjugate K f := by
    intro y
    obtain ⟨b,hb⟩ := hk.bddAbove_image (hct y)
    refine ⟨b,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hb ⟨x,x.property,rfl⟩
  have hd : ∀ᵐ y ∂μ, DifferentiableAt ℝ (openConjugate K f) y := by
    simpa using ae_diff_convex_interior μ (open_conjugate_convex hf hne)
  filter_upwards [hd] with y hy
  have hu : ∀ x ∈ K, y ∈ slopes K f x → gradient (openConjugate K f) y = x :=
    fun _ hx hp => gradient_eq_slope isOpen_univ (mem_univ _) hy (open_conjugate_pair hf hx hp).2
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hne (hct y)
  have hp : y ∈ slopes K f x := by
    intro z hz
    have h : ⟪z,y⟫ - f z ≤ ⟪x,y⟫ - f x := hm hz
    rw [real_inner_comm y z,real_inner_comm y x] at h
    rw [inner_sub_right]
    linarith
  exact ⟨(hu x hx hp).symm ▸ hx, (hu x hx hp).symm ▸ hp, hu⟩

/-- A common compact truncation gives convergence without a global growth assumption. -/
theorem compact_inverse_tendsto {K : Set E} (hk : IsCompact K) (hne : K.Nonempty)
    {u : ℕ → E → ℝ} (hu : ∀ i, ContinuousOn (u i) K) (hc : ContinuousOn f K)
    (ht : TendstoUniformlyOn u f atTop K) :
    ∀ᵐ y ∂μ, Tendsto (fun i => gradient (openConjugate K (u i)) y) atTop
      (𝓝 (gradient (openConjugate K f) y)) := by
  have joint {x : E} (hx : x ∈ K) {X : ℕ → E} (hX : ∀ i, X i ∈ K)
      (hl : Tendsto X atTop (𝓝 x)) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
      Tendsto (fun i => u (j i) (X i)) atTop (𝓝 (f x)) := by
    have hv := (hc x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hl,Eventually.of_forall hX⟩)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hj.eventually (Metric.tendstoUniformlyOn_iff.mp ht (ε/2) (half_pos hε)),
      Metric.tendsto_nhds.mp hv (ε/2) (half_pos hε)] with i hi hi'
    have hd : dist (f (X i)) (f x) < ε/2 := hi'
    have he := hi (X i) (hX i)
    rw [dist_comm] at he
    exact (dist_triangle _ (f (X i)) _).trans_lt (by linarith)
  filter_upwards [compact_inverse_ae μ hk hne hc,
    ae_all_iff.mpr (fun i => compact_inverse_ae μ hk hne (hu i))] with y hy hi
  let X := fun i => gradient (openConjugate K (u i)) y
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨p,hp,φ,hφ,hlim⟩ := hk.tendsto_subseq (x := X ∘ ψ) (fun i => (hi (ψ i)).1)
  have hj := hψ.comp hφ.tendsto_atTop
  have hs : y ∈ slopes K f p := by
    intro z hz
    have h1 := joint hp (fun i => (hi (ψ (φ i))).1) hlim hj
    have h2 := joint hz (fun _ => hz) tendsto_const_nhds hj
    apply le_of_tendsto_of_tendsto
      (h1.add ((tendsto_const_nhds (x:=y)).inner ((tendsto_const_nhds (x:=z)).sub hlim))) h2
    exact Eventually.of_forall fun i => (hi (ψ (φ i))).2.1 z hz
  rw [hy.2.2 p hp hs]
  exact ⟨φ,hlim⟩

theorem compact_push_limit {K : Set E} (hk : IsCompact K) (hne : K.Nonempty)
    {u : ℕ → E → ℝ} (hu : ∀ i, ContinuousOn (u i) K) (hc : ContinuousOn f K)
    (ht : TendstoUniformlyOn u f atTop K) {S : Set E} (hs : IsCompact S) :
    CompactTestLimit (fun i => (μ.restrict S).map (gradient (openConjugate K (u i))))
      ((μ.restrict S).map (gradient (openConjugate K f))) := by
  intro g hg hgs _
  have hw := hg.measurable.ennreal_ofReal
  simp_rw [lintegral_map hw (gradient_measurable _)]
  obtain ⟨B,hB,hgB⟩ := compact_test_bound hg hgs
  refine tendsto_lintegral_of_dominated_convergence (fun _ => B)
    (fun i => hw.comp (gradient_measurable _))
    (fun i => Eventually.of_forall fun y => hgB _) ?_ ?_
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top hB hs.measure_lt_top.ne
  filter_upwards [ae_restrict_of_ae (s:=S) (compact_inverse_tendsto μ hk hne hu hc ht)] with y hy
  exact ((ENNReal.continuous_ofReal.comp hg).tendsto _).comp hy
end P21481
