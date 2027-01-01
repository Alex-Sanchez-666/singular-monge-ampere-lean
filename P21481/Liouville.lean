import P21481.RescaleFastAlternative
import P21481.RadialExactProfile
import P21481.RestoreDensityBounds
import P21481.RadialExcludesFast
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [NeZero (Module.finrank ℝ E)]

variable [MeasurableSpace E] [BorelSpace E]

/-- Growth and rigidity at arbitrary positive density. -/
theorem liouville (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E:=E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ D > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e,
      ∀ u : EntirePotential μ, u.PinchedAt D ε →
      let d := Module.finrank ℝ E
      let b := D^((d:ℝ)⁻¹)
      let A := RadialEstimate u.f (b • W) (C*b*ε)
      let B := FastAlternative u.f ε
      (A ∨ B) ∧ (A → ¬ B) ∧ (ε = 0 → A →
        u.f = b • W ∧ TendstoLocallyUniformly
          (fun R : ℝ => fun x => u.f (R • x)/sphereMaximum u.f R)
          (fun x => ‖x‖^(1+1/(d:ℝ))) atTop) := by
  intro W
  obtain ⟨e,he,C,hC,h⟩ := normalized_alternatives μ dir cmp reg sch modulus spec ae be alex bl bm' bm hd
  refine ⟨e,he,C,hC,?_⟩
  intro D hD ε hε u hu d b A B
  have hb : 0 < b := Real.rpow_pos_of_pos hD _
  have hpow : b^Module.finrank ℝ E = D := Real.rpow_inv_natCast_pow hD.le (Nat.zero_lt_of_lt hd).ne'
  refine ⟨?_,fun ha => radial_excludes_fast u.convex u.nonneg ha,?_⟩
  · obtain ⟨v,hv,heq⟩ := normalize_density hb hpow hu
    rcases h ε hε v hv with hR|hF
    · left
      unfold A
      rw [heq]
      exact restore_linear_bound (Nat.zero_lt_of_lt hd) hb hR
    right
    unfold B
    rw [heq]
    exact rescale_fast_alternative hb (continuousOn_univ.mp (v.convex.continuousOn isOpen_univ)) hF
  intro h0 ha
  unfold A at ha
  rw [h0,mul_zero] at ha
  exact radial_exact_profile u.convex u.zero hb (inv_pos.mp (ball_density_pos μ)) ha

end P21481
