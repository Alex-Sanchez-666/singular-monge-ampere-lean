import P21481.PlaneEntireGrowth
import P21481.PlaneChartSlope
import P21481.PlaneEntireStrict
import P21481.PlaneChartGreen
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NeZero (Module.finrank ℝ E)]

theorem plane_green_reduction (μ : Measure E) [μ.IsAddHaarMeasure]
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
    StrictConvexOn ℝ univ u.f ∧ DifferentiableAt ℝ u.f 0 ∧
    ∃ V : Submodule ℝ E, PlaneGrowthData u.f V ∧
      (∃ e : V, ‖e‖ = 1) ∧ (∃ w : Vᗮ, ‖w‖ = 1) ∧
      ∀ e : V, ‖e‖ = 1 → ∀ w : Vᗮ, ‖w‖ = 1 →
      (∀ x : E, x ≠ 0 → DifferentiableAt ℝ u.f x) →
      PlaneClassical u.f (e:E) (w:E) (D/(2*μ.real (ball (0:E) 1))) →
      ∀ P : ℝ, 1 < P →
      PlaneGreenIdentity (u.f ∘ planeChart (e:E) (w:E))
        (planeGradient u.f (e:E) (w:E) (e:E)) (planeGradient u.f (e:E) (w:E) (w:E))
        (D/(2*μ.real (ball (0:E) 1))) P := by
  obtain ⟨hs,h0⟩ := plane_entire_strict μ hd u hD hu
  obtain ⟨V,hV⟩ := plane_entire_growth μ dir cmp reg sch modulus spec ae be alex bl bm' bm hd u hD hu hn
  have hrank := hV.1
  have ha (v : V) (hnorm : ‖v‖ = 1) :
      Tendsto (fun r : ℝ => u.f (r • (v:E))/sphereMaximum u.f r) atTop (𝓝 1) := by
    have h1 := hV.2.2.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (v:E))
    rw [V.orthogonalProjectionOnto_mem_subspace_eq_self,hnorm,Real.one_rpow] at h1
    exact h1
  have hv := V.finrank_add_finrank_orthogonal
  let : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
  let : Nontrivial Vᗮ := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ Vᗮ)
  refine ⟨hs,h0,V,hV,exists_norm_eq V zero_le_one,exists_norm_eq Vᗮ zero_le_one,?_⟩
  intro e he w hw hdiff hr P hp
  have hder : Differentiable ℝ u.f := by
    intro x
    by_cases hx : x = 0
    · rwa [hx]
    exact hdiff x hx
  have hvol : 0 < μ.real (ball (0:E) 1) := inv_pos.mp (ball_density_pos μ)
  exact plane_chart_green (by positivity : 0 < D/(2*μ.real (ball (0:E) 1))) hp u.zero u.nonneg hs hder (e:E) (w:E)
    he (plane_chart_slope hV.2.2.2 u.convex hder (e:E) he w hw hr) hV.2.1 (ha e he)
    (by simpa only [Submodule.coe_neg,smul_neg,neg_smul] using ha (-e) (by simpa using he))

end
end P21481
