import P21481.UniformCrossingBounds
import P21481.FastBlockValues
import P21481.EntireOfOrderedDomains
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem entire_of_tuned_sections (hw : BallAlexandrovStability (volume : Measure E))
    (V : Submodule ℝ E) {e g : E} (he : e ∈ V) (hg : g ∈ Vᗮ)
    (he' : ‖e‖ = 1) (hg' : ‖g‖ = 1)
    (ht : ∀ M : ℝ, ∃ (D : Set E) (F : E → ℝ) (H r : ℝ),
      M < H ∧ FastDomain volume V D F H ∧ UnitCrossing D F e r ∧ UnitCrossing D F g (2*r)) :
    ∃ u : EntirePotential (volume : Measure E), u.ν = singularRadialMeasure volume ∧
      OrderedBlocks V u.f ∧ (∃ t > (0:ℝ), u.f (t • e) = 1 ∧ u.f ((2*t) • g) = 1) ∧
      (∀ (d : ℕ) (ω : ℝ), u.f ≠ modelRadial d ω) := by
  choose D F H r hH hf hx hy using fun i : ℕ => ht ((i:ℝ)+1)
  have htH : Tendsto H atTop atTop :=
    tendsto_atTop_mono (show (fun i : ℕ => (i:ℝ)) ≤ H from fun i => by change (i:ℝ) ≤ H i; linarith [hH i]) tendsto_natCast_atTop_atTop
  have hh (i : ℕ) : 1 < H i := by linarith [hH i,Nat.cast_nonneg (α:=ℝ) i]
  obtain ⟨a,ha,B,_,hbound⟩ := uniform_crossing_bounds (volume : Measure E)
  have h1 (i : ℕ) := hbound V _ _ _ (hf i) (hh i) e he g hg he' hg' _ _ (hx i) (hy i)
  obtain ⟨b,hb,hc⟩ := uniform_fast_contraction (volume : Measure E)
  refine entire_of_ordered_domains hw V F D H htH (fun i => (hf i).cont)
    (fun i x h => ((hf i).bounds x h).1) (fun i => zero_le_one.trans (hh i).le)
    (fun i => (hf i).boundary) (fun i => (hf i).convex) (half_pos ha) hb
    (fun i => ((h1 i).2.2 le_rfl).2) ?_ (fun i => (hf i).zero)
    (r:=r) (B:=B) (fun i => ⟨(hx i).pos.le,(h1 i).2.1⟩) he' hg'
    (fun i => ⟨(hx i).mem,(hx i).level⟩) (fun i => ⟨(hy i).mem,(hy i).level⟩)
    (fun i => (hf i).block_values.1)
    (fun i x h z hz h' hd _ => (hf i).block_values.2 x h z hz h' hd)
    (fun i A ha hs => ((hf i).mass A (hs.trans interior_subset) ha).symm)
  intro i h hp hl x hd hu
  have f := hf i
  obtain ⟨hm,hlt⟩ := hc _ _ _ f.opened f.bounded f.convex f.cont f.center f.zero
    f.bounds f.boundary f.even f.mass h hp hl x (subset_closure hd) hu
  exact ⟨hm,hlt.le⟩

end P21481
