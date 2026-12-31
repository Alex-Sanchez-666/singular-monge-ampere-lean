import P21481.BodyImageLimit
import P21481.ScalePotential
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Replace the diameter normalization by the scalar one without losing
local uniformity in the height variable. -/
theorem scalar_round_limit
    (K : ℕ → Ioi (0:ℝ) → Set E) (B : ℕ → Ioi (0:ℝ) → NonemptyCompacts E)
    (f : Ioi (0:ℝ) → NonemptyCompacts E) (hf : Continuous f)
    (hB : TendstoLocallyUniformly B f atTop)
    {a l t : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hl : ∀ i, 0 < l i)
    (hK : ∀ i v, (B i v : Set E) = (a i)⁻¹ • K i v)
    {m c β : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hd : Tendsto (fun i => a i / l i) atTop (𝓝 m))
    (hs : Tendsto (fun i => l i / t i ^ β) atTop (𝓝 c))
    (hr : ∀ v, (f v : Set E) = v.val ^ β • closedBall 0 (1/2)) :
    ∃ (r : ℝ) (A : ℕ → Ioi (0:ℝ) → NonemptyCompacts E) (g : Ioi (0:ℝ) → NonemptyCompacts E),
      0 < r ∧ TendstoLocallyUniformly A g atTop ∧
      (∀ i v, (A i v : Set E) = (t i ^ β)⁻¹ • K i v) ∧
      ∀ v, (g v : Set E) = closedBall 0 (r * v.val ^ β) := by
  let I := ContinuousLinearMap.id ℝ E
  let b := fun i => (a i / l i) * (l i / t i ^ β)
  have h : Tendsto (fun i => b i • I) atTop (𝓝 ((m*c) • I)) :=
    (hd.mul hs).smul tendsto_const_nhds
  refine ⟨m*c/2,_,_,by positivity,bodyImage_limit hf hB h,?_,?_⟩
  · intro i v
    change b i • (B i v : Set E) = _
    rw [hK,smul_smul]
    have he : b i * (a i)⁻¹ = (t i ^ β)⁻¹ := by
      have h1 := ha i
      have h2 := hl i
      unfold b
      simp only [div_eq_mul_inv]
      field_simp
    rw [he]
  · intro v
    change (m*c) • (f v : Set E) = _
    have hv := v.property
    have hp : 0 < m*c * v.val ^ β := mul_pos (mul_pos hm hc) (Real.rpow_pos_of_pos hv _)
    rw [hr,smul_smul,smul_closedBall _ _ (by norm_num : (0:ℝ) ≤ 1/2),
      smul_zero,Real.norm_of_nonneg hp.le]
    congr 1
    ring

end P21481
