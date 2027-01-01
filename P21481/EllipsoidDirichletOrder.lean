import P21481.BlockEllipsoid
import P21481.OrderedBlockDirichlet
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem ellipsoid_dirichlet_order (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : AlexandrovDirichlet μ) (hp : AlexandrovZeroComparison μ)
    (V : Submodule ℝ E) {R L : ℝ} (hr : 0 < R) (hl : R ≤ L) :
    let S := blockEllipsoid V R L
    ∃ (u : E → ℝ) (H : ℝ), 0 ≤ H ∧ ConvexOn ℝ S u ∧ ContinuousOn u (closure S) ∧
      u 0 = 0 ∧ (∀ x ∈ S, 0 ≤ u x ∧ u x ≤ H) ∧ (∀ x ∈ frontier S, u x = H) ∧
      (∀ A ⊆ S, MeasurableSet A → μ (slopeImage S u A) = singularRadialMeasure μ A) ∧
      (∀ x ∈ V, ∀ z ∈ Vᗮ, ∀ y ∈ V, ∀ w ∈ Vᗮ, ‖x‖ = ‖y‖ → ‖z‖ = ‖w‖ →
        x+z ∈ S → y+w ∈ S → u (x+z) = u (y+w)) ∧
      ∀ x ∈ V, ∀ z ∈ Vᗮ, ‖x‖ = ‖z‖ → ‖x‖ ≤ R → u z ≤ u x := by
  intro S
  obtain ⟨ho,hb,hc,hz,hs⟩ := block_ellipsoid_data V hr hl
  obtain ⟨u,H,hH,hv,hu,h0,hn,hf,hm,hsym,hord⟩ :=
    ordered_block_dirichlet μ hd hp V ho hb hc hz hs
  refine ⟨u,H,hH,hv,hu,h0,hn,hf,hm,hsym,?_⟩
  intro x hx z hz' he hle
  have hpos := hr.trans_le hl
  have hi (t : ℝ) (ht : 0 < t) (ht' : t < 1) : t • x ∈ S := by
    change ‖t • x‖^2 + ((L/R)^2 - 1) * ‖V.starProjection (t • x)‖^2 < L^2
    rw [map_smul,V.starProjection_eq_self_iff.mpr hx,norm_smul,Real.norm_of_nonneg ht.le]
    have h : L/R * (t * ‖x‖) < L := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ hr]
      exact mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left hle ht.le).trans_lt
        (mul_lt_of_lt_one_left hr ht')) hpos
    have h' := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow] at h'
    linarith
  have hh : ∀ᶠ t : ℝ in 𝓝[<] 1, t • x ∈ S ∧ t • z ∈ S ∧ u (t • z) ≤ u (t • x) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    have hx' := hi t ht.1 ht.2
    have he' : ‖t • x‖ = ‖t • z‖ := by simp only [norm_smul,he]
    refine ⟨hx',hs _ hx' _ he'.symm ?_,hord _ (V.smul_mem t hx) _ (Vᗮ.smul_mem t hz') he' hx'⟩
    rw [V.starProjection_eq_self_iff.mpr (V.smul_mem t hx),he']
    exact V.norm_starProjection_apply_le _
  have ht (y : E) : Tendsto (fun t : ℝ => t • y) (𝓝[<] 1) (𝓝 y) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using h.smul (tendsto_const_nhds (x:=y))
  have hconv (y : E) (hy : ∀ᶠ t : ℝ in 𝓝[<] 1, t • y ∈ S) :
      Tendsto (fun t : ℝ => u (t • y)) (𝓝[<] 1) (𝓝 (u y)) :=
    (hu y (mem_closure_of_tendsto (ht y) hy)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht y,hy.mono (fun _ h => subset_closure h)⟩)
  exact le_of_tendsto_of_tendsto (hconv z (hh.mono fun _ h => h.2.1))
    (hconv x (hh.mono fun _ h => h.1)) (hh.mono fun _ h => h.2.2)

end P21481
