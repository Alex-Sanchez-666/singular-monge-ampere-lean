import P21481.HeightLimit
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem convex_fiber_le (μ : Measure E) [μ.IsAddHaarMeasure] {D : Set E}
    {f : E → ℝ} (ho : IsOpen D) (hc : ConvexOn ℝ D f) (W : Submodule ℝ E)
    (hg : ∀ᵐ z ∂μ, z ∈ D → gradient f z ∈ W)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D)
    (he : W.orthogonalProjectionOnto x = W.orthogonalProjectionOnto y) : f x ≤ f y := by
  have hd := ae_diff_convex_interior μ hc
  rw [ho.interior_eq] at hd
  have ha := hg.and hd
  let T := fun z : E => z + (y-x)
  have ht : Tendsto T (𝓝 x) (𝓝 y) := by
    simpa [T,add_comm] using (show Tendsto (fun z : E => z) (𝓝 x) (𝓝 x) from tendsto_id).add_const (y-x)
  have hf := hc.continuousOn ho
  by_contra! h
  have hu : ∀ᶠ z in 𝓝 x, z ∈ D ∧ T z ∈ D ∧ f (T z) < f z :=
    Eventually.and (ho.mem_nhds hx) (Eventually.and (ht (ho.mem_nhds hy))
      (tendsto_order.1 (show Tendsto (fun z => f (T z) - f z) (𝓝 x) (𝓝 (f y - f x)) from
        ((hf.continuousAt (ho.mem_nhds hy)).tendsto.comp ht).sub
          (hf.continuousAt (ho.mem_nhds hx)).tendsto) |>.2 _ (sub_neg.mpr h) |>.mono
            fun _ h' => sub_neg.mp h'))
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp ((Measure.dense_of_ae ha) x) _ hu
  have hp := gradient_slope ho hc hz.1 (hz'.2 hz.1)
  have hw : gradient f z ∈ W := hz'.1 hz.1
  have hi := hp _ hz.2.1
  have he' : ⟪gradient f z,y-x⟫ = 0 := by
    rw [← W.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨gradient f z,hw⟩ (y-x),
      map_sub,he,sub_self,inner_zero_right]
  rw [show T z - z = y-x by unfold T; abel,he',add_zero] at hi
  exact hz.2.2.not_ge hi

end P21481
