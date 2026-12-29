import P21481.InnerCopy
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Metric Set
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem innerCopy_convex {e a : E} {S : Set E} (hc : Convex ℝ S) :
    Convex ℝ (innerCopy e a S) := by
  intro x hx y hy b c hb hc' hbc
  let m := -((1/4:ℝ) • (e+a))
  have hm := (hc.smul (1/2:ℝ)) (show x+m ∈ (1/2:ℝ) • S from hx)
    (show y+m ∈ (1/2:ℝ) • S from hy) hb hc' hbc
  change b • x + c • y + m ∈ (1/2:ℝ) • S
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hbc,one_smul] at hm
  exact hm

theorem innerCopy_center {e a : E} {S : Set E} (hc : Convex ℝ S)
    (he : e ∈ S) (ha : a ∈ S) :
    (1/2:ℝ) • (e+a) ∈ innerCopy e a S := by
  have hm := hc he ha (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← smul_add] at hm
  refine mem_smul_set.mpr ⟨_,hm,?_⟩
  change (1/2:ℝ) • ((1/2:ℝ) • (e+a)) =
    (1/2:ℝ) • (e+a) + -((1/4:ℝ) • (e+a))
  rw [smul_smul,← neg_smul,← add_smul]
  norm_num

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Transfer a lower comparison on a neighborhood of m to every
open convex subset of the ambient ball containing m. -/
theorem transfer_lower {D : Set E} {v : E → ℝ} {e m : E} {R r c : ℝ}
    (hR : 0 < R) (hm : m ∈ closedBall e R) (hr : 0 < r) (hc : 0 < c)
    (hl : ∀ A : Set E, IsOpen A → A ⊆ closedBall m r →
      c * μ.real A ≤ μ.real (slopeImage D v A)) :
    ∃ b > 0, ∀ A : Set E, IsOpen A → Convex ℝ A → A ⊆ closedBall e R →
      m ∈ A → μ (slopeImage D v A) ≠ ⊤ →
      b * μ.real A ≤ μ.real (slopeImage D v A) := by
  let t := min 1 (r / (2*R))
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htR : t * (2*R) ≤ r := (le_div_iff₀ (by positivity : 0 < 2*R)).mp (min_le_right _ _)
  refine ⟨c * t ^ Module.finrank ℝ E,by positivity,?_⟩
  intro A ho hconv hs hmA hf
  let B := AffineMap.homothety m t '' A
  have hbo : IsOpen B := AffineMap.homothety_isOpenMap m t ht.ne' A ho
  have hba : B ⊆ A := by
    rintro _ ⟨x,hx,rfl⟩
    rw [AffineMap.homothety_eq_lineMap,AffineMap.lineMap_apply_module]
    exact hconv hmA hx (sub_nonneg.mpr ht1) ht.le (by ring)
  have hbr : B ⊆ closedBall m r := by
    rintro _ ⟨x,hx,rfl⟩
    have hxm : dist x m ≤ 2*R := by
      linarith [dist_triangle_right x m e,mem_closedBall.mp (hs hx),mem_closedBall.mp hm]
    rw [mem_closedBall,AffineMap.homothety_eq_lineMap,AffineMap.lineMap_apply_module',
      dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg ht.le,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hxm ht.le).trans htR
  have him : slopeImage D v B ⊆ slopeImage D v A := by
    rintro y ⟨x,hx,hy⟩
    exact ⟨x,hba hx,hy⟩
  have h := (hl B hbo hbr).trans (measureReal_mono him hf)
  have hmass : μ.real B = t ^ Module.finrank ℝ E * μ.real A := by
    unfold B
    rw [measureReal_def,μ.addHaar_image_homothety,abs_of_pos (pow_pos ht _),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),measureReal_def]
  rwa [hmass,← mul_assoc] at h
end P21481
