import P21481.NestedAxes
import P21481.SectionFrames
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

variable [Nontrivial E]

theorem split_volume_lower (f : E → ℝ)
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d)
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ t in atTop, ∀ i < k, c * diam (sectionAt univ f t) ≤ (p t).l i) :
    ∃ b > (0:ℝ), ∀ᶠ t in atTop, b * diam (sectionAt univ f t)^k.val ≤ volumeFactor (L t) := by
  let B := 2*(Module.finrank ℝ E:ℝ)
  have hB : 0 < B := by
    have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold B
    positivity
  let g := fun i => if i ∈ Finset.Iio k then c else (p 1).l i / B
  have hg (i) : 0 < g i := by
    unfold g
    split
    · exact hc
    exact div_pos ((p 1).pos i) hB
  refine ⟨∏ i, g i,Finset.prod_pos (fun i _ => hg i),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hl] with t ht h
  let A := diam (sectionAt univ f t)
  have he : A^k.val = ∏ i, (if i ∈ Finset.Iio k then A else 1) := by
    rw [Fintype.prod_ite_mem,Finset.prod_const,Fin.card_Iio]
  rw [he,← Finset.prod_mul_distrib,(p t).product]
  apply Finset.prod_le_prod₀
  · intro i _
    apply mul_nonneg (hg i).le
    split
    · exact diam_nonneg
    exact zero_le_one
  intro i _
  unfold g
  split_ifs with hi
  · exact h i (Finset.mem_Iio.mp hi)
  rw [mul_one,div_le_iff₀ hB,mul_comm]
  exact nested_axes (p 1) (p t) hB.le (hf 1 one_pos).1 (sectionAt_mono ht)
    (hf t (one_pos.trans_le ht)).2 i

end P21481
