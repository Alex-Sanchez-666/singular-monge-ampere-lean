import P21481.ContactDimension
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

variable {d : ℕ}

omit [FiniteDimensional ℝ E] in
theorem moving_zero_limit {α : Type*} {l : Filter α} [l.NeBot]
    {v : α → E → ℝ} {V : α → Set E} {x : α → E} {z : E}
    {b : α → ℝ} {c M : ℝ}
    (ht : Tendsto (fun i => v i z) l (𝓝 c)) (hx : Tendsto x l (𝓝 z))
    (hb : Tendsto b l (𝓝 0))
    (hs : ∀ᶠ i in l, ∃ p ∈ slopes (V i) (v i) z, ‖p‖ ≤ M)
    (h : ∀ᶠ i in l, x i ∈ V i ∧ v i (x i) ≤ b i) : c ≤ 0 := by
  have h0 : Tendsto (fun i => M * ‖z-x i‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=z)).sub hx).norm.const_mul M
  have h1 := ht.sub h0
  rw [sub_zero] at h1
  apply le_of_tendsto_of_tendsto h1 hb
  filter_upwards [hs,h] with i hi hh
  obtain ⟨p,hp,hm⟩ := hi
  have h2 := hp _ hh.1
  have h3 := (real_inner_le_norm p (z-x i)).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  rw [inner_sub_right] at h2 h3
  linarith [hh.2]
end P21481
