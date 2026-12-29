import P21481.Graph
import P21481.Normalize
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

theorem compact_ultralimit {α β : Type*} [TopologicalSpace β] (F : Ultrafilter α)
    {K : Set β} (hk : IsCompact K) {f : α → β}
    (h : ∀ᶠ i in (F : Filter α), f i ∈ K) :
    ∃ x ∈ K, Tendsto f (F : Filter α) (𝓝 x) :=
  hk.ultrafilter_le_nhds' (F.map f) h

omit [FiniteDimensional ℝ E] in
theorem limit_slope_pair {α : Type*} {l : Filter α} [l.NeBot]
    {V : α → Set E} {v : α → E → ℝ} {X P : α → E} {x p : E}
    (ht : ∀ z, Tendsto (fun i => v i z) l (𝓝 (u z)))
    (hD : ∀ z, ∀ᶠ i in l, z ∈ V i)
    (hx : Tendsto X l (𝓝 x)) (hp : Tendsto P l (𝓝 p))
    (hs : ∀ᶠ i in l, X i ∈ V i ∧ P i ∈ slopes (V i) (v i) (X i))
    {M : ℝ} (hM : ∀ᶠ i in l, ∃ q ∈ slopes (V i) (v i) x, ‖q‖ ≤ M) :
    p ∈ slopes univ u x := by
  intro z _
  have h0 : Tendsto (fun i => M * ‖x-X i‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=x)).sub hx).norm.const_mul M
  have h1 := ((ht x).sub h0).add (hp.inner (tendsto_const_nhds.sub hx : Tendsto
    (fun i => z-X i) l (𝓝 (z-x))))
  rw [sub_zero] at h1
  apply le_of_tendsto_of_tendsto h1 (ht z)
  filter_upwards [hs,hM,hD z] with i hi hq hz
  obtain ⟨q,hq,hb⟩ := hq
  have h2 := hq (X i) hi.1
  have h3 := (real_inner_le_norm q (x-X i)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [inner_sub_right] at h2 h3
  linarith [hi.2 z hz]
end P21481
