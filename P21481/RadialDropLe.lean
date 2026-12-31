import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem radial_drop_le {D : Set E} {f : E → ℝ} {x p : E} (v : ℝ)
    (ho : IsOpen D) (hx : x ∈ D) (hp : p ∈ slopes D f x)
    (hn : ∀ y, 0 ≤ sectionDepth D f v y) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ⟪x,p⟫ ≤
      n * (ENNReal.ofReal (sectionDepth D f v x) -
        ENNReal.ofReal (sectionDepth D f v ((1+(n:ℝ)⁻¹) • x))) := by
  have ht : Tendsto (fun n : ℕ => (1 + (n:ℝ)⁻¹) • x) atTop (𝓝 x) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_add 1).smul_const x
  filter_upwards [ht (ho.mem_nhds hx),eventually_gt_atTop 0] with n h hpos
  change (1 + (n:ℝ)⁻¹) • x ∈ D at h
  have hi := hp _ h
  rw [add_smul,one_smul,add_sub_cancel_left,real_inner_smul_right,real_inner_comm x p] at hi
  rw [← ENNReal.ofReal_sub _ (hn _),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),sectionDepth,indicator_of_mem hx,indicator_of_mem h]
  apply ENNReal.ofReal_le_ofReal
  have hh : (n:ℝ)⁻¹ * ⟪x,p⟫ ≤ f ((1+(n:ℝ)⁻¹) • x) - f x := by
    rw [add_smul,one_smul]
    linarith
  linarith [(inv_mul_le_iff₀ (by positivity : (0:ℝ) < n)).mp hh]

end P21481
