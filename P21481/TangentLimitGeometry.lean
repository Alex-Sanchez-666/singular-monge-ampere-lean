import P21481.TangentBounds
import P21481.SlopeMassLimit
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

variable {d : ℕ} {F : Ultrafilter ℝ} {U : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem tangent_limit_geometry (hd : 0 < d) (ho : IsOpen D) (h0 : (0:E) ∈ D)
    (hc : ConvexOn ℝ D u) (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z)
    (hF : (F : Filter ℝ) ≤ 𝓝[>] 0)
    (ht : ∀ z, Tendsto (fun r => tangentScale d r u z) (F : Filter ℝ) (𝓝 (U z))) :
    ConvexOn ℝ univ U ∧ (∀ z, 0 ≤ U z) ∧
      ∀ z ∈ D, u z = 0 → ∀ t : ℝ, 0 ≤ t → U (t • z) = 0 := by
  have hd' (z : E) : ∀ᶠ r in (F : Filter ℝ), (r^d) • z ∈ D :=
    ((tangent_eventually hd (isCompact_singleton (x:=z)) (ho.mem_nhds h0)).mono
      (fun _ h => h z (mem_singleton _))).filter_mono hF
  have hp : ∀ᶠ r in (F : Filter ℝ), 0 < r := hF self_mem_nhdsWithin
  have hnn (z : E) : 0 ≤ U z := by
    apply ge_of_tendsto (ht z)
    filter_upwards [hd' z,hp] with r hz hr
    exact div_nonneg (hn _ hz) (by positivity : 0 ≤ r^d*r)
  refine ⟨⟨convex_univ,?_⟩,hnn,?_⟩
  · intro x _ y _ a b ha hb hab
    apply le_of_tendsto_of_tendsto (ht (a • x+b • y)) (((ht x).const_smul a).add ((ht y).const_smul b))
    filter_upwards [hd' x,hd' y,hp] with r hx hy hr
    have h := hc.2 hx hy ha hb hab
    simp only [tangentScale,smul_add,smul_eq_mul]
    rw [smul_comm (r^d) a,smul_comm (r^d) b,← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right h (by positivity)
  intro z hz hzero t ht0
  apply le_antisymm _ (hnn _)
  apply le_of_tendsto (ht (t • z))
  have hl : Tendsto (fun r : ℝ => r^d*t) (F : Filter ℝ) (𝓝 0) := by
    simpa [hd.ne'] using ((show Tendsto (fun r : ℝ => r) (F : Filter ℝ) (𝓝 0) from
      hF.trans nhdsWithin_le_nhds).pow d).mul_const t
  filter_upwards [hp,hl.eventually (gt_mem_nhds zero_lt_one)] with r hr hrt
  have hi := hc.2 hz h0 (show 0 ≤ r^d*t by positivity) (sub_nonneg.mpr hrt.le)
    (show r^d*t + (1-r^d*t) = 1 by ring)
  simp only [smul_zero,add_zero,hzero,hu] at hi
  unfold tangentScale
  rw [smul_smul]
  exact div_nonpos_of_nonpos_of_nonneg hi (by positivity)
end P21481
