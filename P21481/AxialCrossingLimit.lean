import P21481.OrderedBlocks
import P21481.JointLocalLimit
import P21481.ModelRadialMass
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

omit [FiniteDimensional ℝ E] in
theorem ordered_blocks_of_exhaustion (V : Submodule ℝ E) {f : ℕ → E → ℝ}
    {u : E → ℝ} (hu : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (u x)))
    (hr : ∀ x ∈ V, ∀ z ∈ Vᗮ, ∀ y ∈ V, ∀ w ∈ Vᗮ, ‖x‖ = ‖y‖ → ‖z‖ = ‖w‖ →
      ∀ᶠ i in atTop, f i (x+z) = f i (y+w))
    (ho : ∀ x ∈ V, ∀ z ∈ Vᗮ, ‖x‖ = ‖z‖ → ∀ᶠ i in atTop, f i z ≤ f i x) :
    OrderedBlocks V u := by
  constructor
  · intro x hx z hz y hy w hw he he'
    exact tendsto_nhds_unique ((hu _).congr' (hr x hx z hz y hy w hw he he')) (hu _)
  intro x hx z hz he
  exact le_of_tendsto_of_tendsto (hu z) (hu x) (ho x hx z hz he)

omit [FiniteDimensional ℝ E] in
theorem axial_crossing_limit {f : ℕ → E → ℝ} {u : E → ℝ}
    (hc : Continuous u) (hu : TendstoLocallyUniformly f u atTop)
    {r : ℕ → ℝ} {a : ℝ} (hr : Tendsto r atTop (𝓝 a))
    {x : E} (hh : ∀ i, f i (r i • x) = 1) : u (a • x) = 1 := by
  have ht := (joint_local_limit hc).mp hu (a • x)
  have h := ht.comp (tendsto_id.prodMk (hr.smul (tendsto_const_nhds (x:=x))))
  exact tendsto_nhds_unique (h.congr (fun i => hh i)) tendsto_const_nhds

omit [FiniteDimensional ℝ E] in
theorem axial_ratio_nonradial {u : E → ℝ} (hc : ConvexOn ℝ univ u) (hz : u 0 = 0)
    {x z : E} (he : ‖x‖ = ‖z‖) (hx : u x = 1) (hz' : u ((2:ℝ) • z) = 1) :
    u x ≠ u z ∧ ∀ (d : ℕ) (ω : ℝ), u ≠ modelRadial d ω := by
  have h := hc.2 (mem_univ (0:E)) (mem_univ ((2:ℝ) • z))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [smul_zero,zero_add,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul,
    hz,hz',smul_eq_mul,smul_eq_mul] at h
  have hn : u x ≠ u z := by linarith
  refine ⟨hn,?_⟩
  intro d ω hu
  apply hn
  rw [hu]
  simp only [modelRadial,he]

end P21481
