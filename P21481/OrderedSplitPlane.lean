import P21481.ChartLocalProfile
import P21481.OrderedLocalPlane
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [NeZero (Module.finrank ℝ E)] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem ordered_split_plane
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (u : EntirePotential μ) (hu : u.Pinched 0)
    (V : Submodule ℝ E) (ho : OrderedBlocks V u.f)
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E)) (hk : 0 < k.val) (hs : AxisSplitting u.f L p k) :
    Module.finrank ℝ V = k.val ∧
    Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection) := by
  have hsaved := hs
  obtain ⟨_,_,_,_,_,_,_,W,hw,hlim⟩ := hs
  have ht : W ≠ ⊤ := by
    intro he
    rw [he,finrank_top] at hw
    omega
  have hb : W ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hw
    omega
  obtain ⟨X,hr,hX⟩ := split_chart_limit alex bl bm' bm rfl u L a hf p k hsaved hu hk W hlim
  let t := fun n : ℕ => (n:ℝ)+1
  have hpos (n) : 0 < t n := by unfold t; positivity
  obtain ⟨A,hp,hA⟩ := hX t hpos (tendsto_atTop_mono
    (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  obtain ⟨c,hc,hl⟩ := chart_local_profile W hk u.convex u.nonneg u.zero hr hp hA
  have he := ordered_local_plane V W ht hb ho (b:=fun n => t n / diam (sectionAt univ u.f (t n)))
    hpos hc (by positivity : 0 < 1+1/(k.val:ℝ)) hl
  subst W
  exact ⟨hw,hlim⟩

end P21481
