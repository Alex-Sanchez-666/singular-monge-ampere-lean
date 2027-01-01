import P21481.EllipsoidUnshiftLimit
import P21481.CrossingContinuousOfValues
import P21481.TuneByCrossingContinuity
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem ellipsoid_crossings_continuous {μ : Measure E} [μ.IsAddHaarMeasure]
    {V : Submodule ℝ E} {R : ℝ} (hr : 0 < R)
    {u : ℝ → E → ℝ} {H r : ℝ → ℝ} {z : E}
    (hf : ∀ L ≥ R, FastDomain μ V (blockEllipsoid V R L) (u L) (H L) ∧
      UnitCrossing (blockEllipsoid V R L) (u L) z (r L)) :
    ContinuousOn r (Ici R) := by
  refine crossing_continuous_of_values (D:=fun L => blockEllipsoid V R L) hf ?_
  intro L hL x hx
  have h (K : ℝ) (hK : R ≤ K) := (hf K hK).1
  obtain ⟨hm,ht⟩ := ellipsoid_unshift_limit hr h hL hx
  have hz := (ellipsoid_unshift_limit hr h hL (h L hL).center).2
  have hsub := ht.sub hz
  rw [(h L hL).zero,zero_sub,sub_neg_eq_add,sub_add_cancel] at hsub
  refine ⟨hm,hsub.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with K hK
  simp only [(h K hK).zero,zero_sub,sub_neg_eq_add,sub_add_cancel]

theorem tuned_ellipsoid_domains (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : AlexandrovDirichlet μ) (hp : AlexandrovZeroComparison μ)
    (V : Submodule ℝ E) {e g : E} (he : e ∈ V) (hg : g ∈ Vᗮ)
    (he' : ‖e‖ = 1) (hg' : ‖g‖ = 1) (M : ℝ) :
    ∃ (D : Set E) (F : E → ℝ) (H r : ℝ),
      M < H ∧ FastDomain μ V D F H ∧ UnitCrossing D F e r ∧ UnitCrossing D F g (2*r) := by
  apply tune_by_crossing_continuity μ hd hp V he hg he' hg' _ M
  intro R hr u H r z _ h
  exact ellipsoid_crossings_continuous (zero_lt_one.trans_le hr)
    (u:=u) (H:=H) (z:=z) (V:=V) (μ:=μ) (fun L hl => ⟨(h L hl).1,(h L hl).2.2⟩)

theorem ordered_entire_solution (hw : BallAlexandrovStability (volume : Measure E))
    (hd : AlexandrovDirichlet (volume : Measure E)) (hp : AlexandrovZeroComparison (volume : Measure E))
    (V : Submodule ℝ E) {e g : E} (he : e ∈ V) (hg : g ∈ Vᗮ)
    (he' : ‖e‖ = 1) (hg' : ‖g‖ = 1) :
    ∃ u : EntirePotential (volume : Measure E), u.ν = singularRadialMeasure volume ∧
      OrderedBlocks V u.f ∧ (∃ t > (0:ℝ), u.f (t • e) = 1 ∧ u.f ((2*t) • g) = 1) ∧
      (∀ (d : ℕ) (ω : ℝ), u.f ≠ modelRadial d ω) :=
  entire_of_tuned_sections hw V he hg he' hg'
    (tuned_ellipsoid_domains volume hd hp V he hg he' hg')

end P21481
