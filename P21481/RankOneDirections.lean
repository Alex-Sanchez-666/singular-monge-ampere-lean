import P21481.AxisNorm
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem rank_one_directions (Q : E →L[ℝ] E) (hQ : ‖Q‖ = 1)
    {e : E} (he : ‖e‖ = 1) (hq : ∀ x, ⟪e,Q x⟫ • e = Q x) :
    {x : E | x ∈ LinearMap.range Q.toLinearMap ∧ ‖x‖ = 1} = {e,-e} := by
  let W := LinearMap.range Q.toLinearMap
  have hex : ∃ y, Q y ≠ 0 := by
    by_contra! h
    have hz : Q = 0 := by ext y; exact h y
    simp [hz] at hQ
  obtain ⟨y,hy⟩ := hex
  have ha : ⟪e,Q y⟫ ≠ 0 := fun h => hy (by rw [← hq y,h,zero_smul])
  have hu : e ∈ W := by
    have hh : Q y ∈ W := ⟨y,rfl⟩
    rw [← hq y] at hh
    have h := W.smul_mem (⟪e,Q y⟫⁻¹) hh
    rwa [inv_smul_smul₀ ha] at h
  ext x
  constructor
  · rintro ⟨⟨z,rfl⟩,hn⟩
    change ‖Q z‖ = 1 at hn
    have hh : |⟪e,Q z⟫| = 1 := by
      have h := congrArg norm (hq z)
      rwa [norm_smul,he,mul_one,Real.norm_eq_abs,hn] at h
    change Q z ∈ ({e,-e} : Set E)
    rw [← hq z]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hh with h|h <;> simp [h]
  rintro (rfl|hx)
  · exact ⟨hu,he⟩
  rw [mem_singleton_iff] at hx
  subst x
  exact ⟨W.neg_mem hu,by rwa [norm_neg]⟩
end P21481
