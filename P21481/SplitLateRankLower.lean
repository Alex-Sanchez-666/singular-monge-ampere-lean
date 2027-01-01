import P21481.OriginalAxisEntry
import P21481.SectionFrames
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

open TopologicalSpace
variable [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem split_late_rank_lower
    (u : EntirePotential μ) (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hs : AxisSplitting u.f L p k)
    {X : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hx : X ∈ lateFamily (fun _ => rotatedInputs u) (fun _ => 1)) : k.val ≤ longDimension X := by
  by_contra! h
  let j : Fin d := ⟨longDimension X,h.trans k.isLt⟩
  obtain ⟨c,hc,_,_,_,_,he,_⟩ := hs
  obtain ⟨T,hT⟩ := eventually_atTop.1 he
  have hb : 0 < 2*(Module.finrank ℝ E:ℝ) := by
    have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
    positivity
  obtain ⟨_,_,t,ht,ht',hsmall⟩ := original_axis_entry j (fun _ => u)
    (fun _ => one_pos) hx rfl hb (half_pos hc) 0 T
  rw [mul_one] at ht'
  have hlen := (hT t ht').1 j (show j < k from h)
  have hbd := (sectionAt_isCompact one_pos ht.le (subset_univ _)
    ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))).isBounded
  have haxis := axis_le_diameter (p t) hbd (hf t ht).1
  have hr : c ≤ (p t).l j / (p t).l 0 := (le_div_iff₀ ((p t).pos 0)).mpr
    ((mul_le_mul_of_nonneg_left haxis hc.le).trans hlen)
  exact (not_le_of_gt (half_lt_self hc)) (hr.trans
    (hsmall _ (p t) _ (hf t ht).1 (hf t ht).2))

end P21481
