import P21481.EllipsoidSolutionSandwich
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


omit [FiniteDimensional ℝ E] in
theorem pull_radius_limit {v : E → ℝ} {x : E} (hv : ContinuousAt v x)
    {l : Filter ℝ} {t : ℝ → ℝ} (ht : Tendsto t l (𝓝 1)) :
    Tendsto (fun i => pullRadius (t i) v x) l (𝓝 (v x)) := by
  have h : Tendsto (fun i => t i • x) l (𝓝 x) := by
    simpa using ht.smul (tendsto_const_nhds (x:=x))
  have h1 := (ht.inv₀ one_ne_zero).rpow_const
    (p:= (Module.finrank ℝ E:ℝ)⁻¹) (Or.inl (inv_ne_zero one_ne_zero))
  simpa [pullRadius,rescaled,Function.comp_def] using
    h1.mul ((hv.tendsto.comp h).div ht one_ne_zero)

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem ellipsoid_unshift_limit {μ : Measure E} [μ.IsAddHaarMeasure]
    {V : Submodule ℝ E} {R : ℝ} (hr : 0 < R)
    {u : ℝ → E → ℝ} {H : ℝ → ℝ}
    (hf : ∀ K ≥ R, FastDomain μ V (blockEllipsoid V R K) (u K) (H K))
    {L : ℝ} (hl : R ≤ L) {x : E} (hx : x ∈ blockEllipsoid V R L) :
    (∀ᶠ K in 𝓝[Ici R] L, x ∈ blockEllipsoid V R K) ∧
      Tendsto (fun K => u K x - H K) (𝓝[Ici R] L) (𝓝 (u L x - H L)) := by
  let a (K : ℝ) := min 1 (L/K)
  let b (K : ℝ) := min 1 (K/L)
  let l := 𝓝[Ici R] L
  have hp := hr.trans_le hl
  have ht : Tendsto (fun K => K) l (𝓝 L) := nhdsWithin_le_nhds
  have ha : Tendsto a l (𝓝 1) := by
    simpa [a,div_self hp.ne'] using
      (tendsto_const_nhds (x:=(1:ℝ))).min ((tendsto_const_nhds (x:=L)).div ht hp.ne')
  have hb : Tendsto (fun K => (b K)⁻¹) l (𝓝 1) := by
    have h : Tendsto b l (𝓝 1) := by
      simpa [b,div_self hp.ne'] using
        (tendsto_const_nhds (x:=(1:ℝ))).min (ht.div_const L)
    simpa using h.inv₀ one_ne_zero
  have hmem : Tendsto (fun K => (b K)⁻¹ • x) l (𝓝 x) := by
    simpa using hb.smul (tendsto_const_nhds (x:=x))
  have f := hf L hl
  let v := fun y => u L y - H L
  have hv : ContinuousAt v x :=
    (f.cont.continuousAt (mem_of_superset (f.opened.mem_nhds hx) subset_closure)).sub
      continuousAt_const
  have hs : ∀ᶠ K in l, x ∈ blockEllipsoid V R K ∧
      pullRadius (a K) v x ≤ u K x - H K ∧ u K x - H K ≤ pullRadius (b K)⁻¹ v x := by
    filter_upwards [hmem.eventually (f.opened.mem_nhds hx),
      (show ∀ᶠ K in l, R ≤ K from self_mem_nhdsWithin)] with K hK hR
    have hk := hr.trans_le hR
    exact ellipsoid_solution_sandwich hp hk f (hf K hR)
      (lt_min one_pos (div_pos hp hk)) (min_le_left _ _) ((le_div_iff₀ hk).mp (min_le_right _ _))
      (lt_min one_pos (div_pos hk hp)) (min_le_left _ _) ((le_div_iff₀ hp).mp (min_le_right _ _)) hK
  exact ⟨hs.mono (fun _ h => h.1),tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (pull_radius_limit hv ha) (pull_radius_limit hv hb)
    (hs.mono (fun _ h => h.2.1)) (hs.mono (fun _ h => h.2.2))⟩

end P21481
