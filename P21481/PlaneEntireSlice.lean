import P21481.PlaneNormalizedSlice
import P21481.PlaneSliceRescale
import P21481.PlaneNormalizedGrowth
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NeZero (Module.finrank ℝ E)]

theorem plane_entire_slice (μ : Measure E) [μ.IsAddHaarMeasure]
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
    (u : EntirePotential μ) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ)
    (hn : ∃ x y : E, ‖x‖ = ‖y‖ ∧ u.f x ≠ u.f y) :
    ∃ V : Submodule ℝ E, PlaneGrowthData u.f V ∧ PlaneSliceProduct u.f V := by
  have hm : u.PinchedAt D 0 := by
    intro S _
    simp [hu,Measure.smul_apply]
  let b := D^((Module.finrank ℝ E:ℝ)⁻¹)
  have hb : 0 < b := Real.rpow_pos_of_pos hD _
  have hpow : b^Module.finrank ℝ E = D :=
    Real.rpow_inv_natCast_pow hD.le (by omega)
  obtain ⟨v,hv,he⟩ := normalize_density hb hpow hm
  obtain ⟨x,y,hxy,hne⟩ := hn
  have hne' : v.f x ≠ v.f y := by
    intro h
    apply hne
    rw [he,Pi.smul_apply,Pi.smul_apply,h]
  obtain ⟨V,hV,hs⟩ := plane_normalized_slice μ dir cmp reg sch modulus spec ae be alex bl bm' bm hd
    v hv ⟨x,y,hxy,hne'⟩
  rw [he]
  exact ⟨V,plane_growth_rescale hb (continuousOn_univ.mp (v.convex.continuousOn isOpen_univ)) hV,plane_slice_rescale hb hs⟩

end
end P21481
