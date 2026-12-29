import P21481.ContactDimension
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

variable {d : ℕ}

open MeasureTheory

theorem no_global_zero_ray [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Module.finrank ℝ E) (hd3 : Module.finrank ℝ E ≤ 3)
    (hc : ConvexOn ℝ univ u) (hn : ∀ z, 0 ≤ u z)
    {m : ℝ} (hm : 0 < m) (hl : ∀ A : Set E, IsCompact A →
      ENNReal.ofReal m * singularRadialMeasure μ A ≤ μ (slopeImage univ u A))
    {w : E} (hw : ‖w‖ = 1) (hz : ∀ t : ℝ, 0 ≤ t → u (t • w) = 0) : False := by
  let S := segment ℝ (0:E) w
  have h : ∀ v ∈ S, ∀ t : ℝ, 0 ≤ t → u (t • v) = 0 := by
    rintro _ ⟨a,b,_,hb,_,rfl⟩ t ht
    rw [smul_zero,zero_add,smul_smul]
    exact hz _ (mul_nonneg ht hb)
  have hj := dimension_of_zero_rays μ hd hc hn (convex_segment (0:E) w)
    (left_mem_segment ℝ _ _) h hm hl
  have hj' : Module.finrank ℝ (Submodule.span ℝ S) = 0 := by
    change 2 * Module.finrank ℝ (Submodule.span ℝ S) < Module.finrank ℝ E - 1 at hj
    omega
  have hs : w ∈ Submodule.span ℝ S := Submodule.subset_span (right_mem_segment ℝ _ _)
  rw [Submodule.finrank_eq_zero.mp hj'] at hs
  have hw0 : w = 0 := hs
  simp [hw0] at hw
end P21481
