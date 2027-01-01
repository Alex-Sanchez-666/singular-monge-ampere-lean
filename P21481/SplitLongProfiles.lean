import P21481.ProjectedTracePositive
import P21481.RoundChartTrace
import P21481.DiameterScaleSubseq
import P21481.SplitCylinderCompactness
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

open TopologicalSpace
variable [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

theorem split_long_profiles
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : Module.finrank ℝ E = d)
    (hw : AlexandrovWeakContinuity μ)
    (u : EntirePotential μ) (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hs : AxisSplitting u.f L p k)
    (hu : u.Pinched 0) (hk : 2 ≤ k.val) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = k.val ∧
      Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection) ∧
      ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → Tendsto t atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c > (0:ℝ), ∀ x ∈ V,
        Tendsto (fun i => u.f ((t (φ i))^((k.val:ℝ)/(k.val+1)) • x) / t (φ i))
          atTop (𝓝 (c * ‖x‖ ^ (1+1/(k.val:ℝ)))) := by
  have hu' := hu.mono (by norm_num : (0:ℝ) ≤ 1/2)
  obtain ⟨V,hv,hlim,_,_,_,hsub⟩ := split_cylinder_compactness μ hd u hu' L a hf p k hk hs
  obtain ⟨X,hr,hchart⟩ := split_chart_limit alex bl bm' bm hd u L a hf p k hs hu (by omega) V hlim
  obtain ⟨C,_,hdiam⟩ := split_diameter_power_upper μ u hu' L a hf p k hk hs
  have he : u.ν = ENNReal.ofReal 1 • singularRadialMeasure μ := by
    ext S hS
    have h := hu S hS
    simp only [sub_zero,add_zero,ENNReal.ofReal_one,one_mul] at h
    simpa using le_antisymm h.2 h.1
  refine ⟨V,hv,hlim,?_⟩
  intro t ht ht'
  obtain ⟨φ,hφ,H,hH⟩ := hsub t ht ht'
  let s := t ∘ φ
  have hs' : Tendsto s atTop atTop := ht'.comp hφ.tendsto_atTop
  have hmass := cylinder_limit_mass μ hw V hv hk u he (t:=s) (fun _ => ht _) hs' hH
  have hlong (x) (hx : x ∈ V) := cylinder_long_trace V k.val (t:=s) hH hx
  have hpos := projected_trace_positive μ V (by omega) one_pos hmass (fun x hx =>
    ge_of_tendsto' (hlong x hx) (fun i => div_nonneg (u.nonneg _) (ht _).le))
  obtain ⟨ψ,hψ,D,hD⟩ := diameter_scale_subseq (t:=s)
    (a:=fun i => diam (sectionAt univ u.f (s i))) (k:=k.val) (C:=C)
    (fun _ => ht _) (fun _ => diam_nonneg) (hs'.eventually hdiam)
  obtain ⟨A,hp,hA⟩ := hchart (s ∘ ψ) (fun _ => ht _) (hs'.comp hψ.tendsto_atTop)
  obtain ⟨c,hc,hl⟩ := round_chart_trace V (by omega : 0 < k.val)
    u.convex u.nonneg u.zero hr hp hA
    (b:=fun i => (s (ψ i))^((k.val:ℝ)/(k.val+1)))
    (fun i => Real.rpow_pos_of_pos (ht _) _) hD
    (H:=H) (fun x hx => (hlong x hx).comp hψ.tendsto_atTop) hpos
  refine ⟨φ,hφ,c,hc,?_⟩
  intro x hx
  rw [← hl x hx]
  exact hlong x hx

end P21481
