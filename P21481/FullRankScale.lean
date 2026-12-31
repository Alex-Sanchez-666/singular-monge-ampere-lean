import P21481.DyadicGauge
import P21481.GaugePowerLevels
import P21481.ProjectedBallOfScalar
import P21481.PhysicalLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem full_rank_scale {t l V : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (hl : ∀ i, 0 < l i) (hv : ∀ i, 0 < V i) (d : ℕ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : Tendsto (fun i => t i / l i / V i) atTop (𝓝 a))
    (hd : Tendsto (fun i => V i / l i ^ d) atTop (𝓝 b)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun i => l i / t i ^ ((d:ℝ)+1)⁻¹) atTop (𝓝 c) := by
  let β := ((d:ℝ)+1)⁻¹
  have hp : 0 < a*b := mul_pos ha hb
  refine ⟨(a*b)⁻¹ ^ β,by positivity,?_⟩
  have h := ((hs.mul hd).inv₀ hp.ne').rpow_const (p := β) (Or.inl (inv_pos.mpr hp).ne')
  refine h.congr' (Eventually.of_forall fun i => ?_)
  have h1 := hl i
  have h2 := ht i
  have h3 := hv i
  have he : (t i / l i / V i * (V i / l i ^ d))⁻¹ = l i ^ (d+1) / t i := by
    rw [pow_succ]
    field_simp
  change (t i / l i / V i * (V i / l i ^ d))⁻¹ ^ β = _
  rw [he,Real.div_rpow (by positivity) h2.le]
  have hβ : β = (↑(d+1:ℕ) : ℝ)⁻¹ := by simp [β]
  rw [hβ,Real.pow_rpow_inv_natCast h1.le (Nat.succ_ne_zero d)]
  simp

end P21481
