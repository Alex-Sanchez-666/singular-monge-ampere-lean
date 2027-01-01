import P21481.RankOneExact
import P21481.SplitLateRankLower
import P21481.SplitLateRankUpper
import P21481.LeastAxisProfile
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

open TopologicalSpace
variable [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

theorem split_late_round
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hs : AxisSplitting u.f L p k)
    {X : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hx : X ∈ lateFamily (fun _ => rotatedInputs u) (fun _ => 1)) (hu : u.Pinched 0) (hk : 0 < k.val) :
    ∀ v, (X v : Set E) = (Submodule.span ℝ (sectionDomain X)).subtype ''
      closedBall 0 ((1/2)*v.val^((k.val:ℝ)+1)⁻¹) := by
  let U := fun _ : ℕ => rotatedInputs u
  let F := lateFamily U (fun _ => 1)
  have hr (Y) (hy : Y ∈ F) : longDimension Y = k.val :=
    le_antisymm (split_late_rank_upper u L a hf p k hs hy)
      (split_late_rank_lower u L a hf p k hs hy)
  have hl (Y) (hy : Y ∈ F) : longDimension Y < Module.finrank ℝ E := by
    rw [hr Y hy,hd]
    exact k.isLt
  have data (Y) (hy : Y ∈ F) :=
    late_projected_member bm (by omega) (fun _ => u) (ε:=fun _ => 0)
      (fun _ => by norm_num) tendsto_const_nhds (fun _ => hu) hy (hl Y hy)
  have dom (Y) (hy : Y ∈ F) : LongDomain (longDimension Y) (sectionDomain Y) := by
    obtain ⟨_,_,h⟩ := data Y hy
    exact h.domain (by rw [hr Y hy]; omega) (hl Y hy)
  obtain ⟨B,W,hw⟩ := data X hx
  have hmin (Y) (hy : Y ∈ F) : longDimension X ≤ longDimension Y := by
    rw [hr X hx,hr Y hy]
  obtain ⟨eq,G,c,e,hg,he,hv,hc,hc',he₀,he',hf',h0,hn,hz,hmass⟩ :=
    hw.full hx hmin (hl X hx) dom
  have hdim : Module.finrank ℝ W = k.val := eq.symm.trans (hr X hx)
  have : Nontrivial W := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ W)
  have law := (least_power_laws μ W Measure.addHaar hx
    (fun Y hy => eq.ge.trans (hmin Y hy)) B
    (fun v hv' hz' hs' hno => by
      by_cases h1 : Module.finrank ℝ W = 1
      · exact rank_one_exact Measure.addHaar h1 v hv' hz' hs'
      exact radial_of_no_loss Measure.addHaar (alex W) (bl W) (bm' W) (by omega) v hv' hno)
    G c e hg he hv hc hc' he₀ he' hf' h0 hn hz hmass).1
  obtain ⟨O,_,_,_,ho,hn',_,hdom,_⟩ := hw
  rw [sectionDomain_span W W.closed_of_finiteDimensional ho hn' hdom,← hdim]
  exact law

end P21481
