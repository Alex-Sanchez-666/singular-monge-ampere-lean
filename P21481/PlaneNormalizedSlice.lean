import P21481.PlaneSliceProduct
import P21481.PlaneGrowthData
import P21481.PlaneTransverseSlope
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NeZero (Module.finrank ℝ E)]

theorem plane_normalized_slice (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : Module.finrank ℝ E = 2)
    (u : EntirePotential μ) (hu : u.Pinched 0)
    (hn : ∃ x y : E, ‖x‖ = ‖y‖ ∧ u.f x ≠ u.f y) :
    ∃ V : Submodule ℝ E, PlaneGrowthData u.f V ∧ PlaneSliceProduct u.f V := by
  have hs := plane_nonradial_split μ dir cmp reg sch modulus spec ae be alex bl bm' bm hd u hu hn
  have hhalf := hu.mono (by norm_num : (0:ℝ) ≤ 1/2)
  obtain ⟨k,hk,V,hV,ht,hg,_,hp⟩ := growth_of_axis_split alex bl bm' bm u hhalf hs
  obtain ⟨j,hj,⟨L,a,hf,hne⟩,hsp⟩ := hs
  let p := fun t => Classical.choice (hne t)
  have hk1 : k.val = 1 := by omega
  have he : j = k := Fin.ext (by omega)
  subst j
  have hlog : Tendsto (fun R => Real.log (sphereMaximum u.f R)/Real.log R) atTop (𝓝 2) := by
    simpa [hk1,one_add_one_eq_two] using hg
  obtain ⟨W,hW,hw⟩ := plane_slice_product rfl hd u hhalf L a hf p k hk1 (hsp L a hf p)
  have heq := (ht L a hf p W).mp hW
  subst W
  refine ⟨V,⟨hV.trans hk1,hlog,?_,?_⟩,hw⟩
  · simpa [hk1,one_add_one_eq_two] using hp hu
  exact plane_transverse_slope rfl hd u hhalf L a hf p k hk1 (hsp L a hf p) V
    ((ht L a hf p V).mpr rfl) hlog

end
end P21481
