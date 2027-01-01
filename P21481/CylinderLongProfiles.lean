import P21481.CylinderSubsequence
import P21481.CylinderLimitOfProfiles
import P21481.ErrorAscoli
open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem cylinder_limit_of_long_profiles (hw : AlexandrovWeakContinuity (volume : Measure E))
    (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k) (hk : 2 ≤ k)
    (u : EntirePotential (volume : Measure E)) {d : ℝ} (hd : 0 < d)
    (hu : u.ν = ENNReal.ofReal d • singularRadialMeasure volume)
    (hsub : ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → Tendsto t atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c > (0:ℝ), ∀ x ∈ V,
        Tendsto (fun i => u.f ((t (φ i))^((k:ℝ)/(k+1)) • x) / t (φ i))
          atTop (𝓝 (c * ‖x‖ ^ (1+1/(k:ℝ))))) :
    let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)
    IsCompact J → Convex ℝ J → (interior J).Nonempty →
      TendstoLocallyUniformly (cylinderPotential V u.f k) (cylinderProfile V J k d) atTop := by
  intro J hj hconv hi
  refine cylinder_limit_of_profiles hw V hv hk u hd hu ?_ hj hconv hi
  intro t hp ht
  obtain ⟨φ,hφ,c,hc,hl⟩ := hsub t hp ht
  obtain ⟨ψ,hψ,H,hH⟩ := cylinder_subsequence V k u.convex u.nonneg hj (t:=t ∘ φ)
    (fun i => hp _) (fun x hx => (hl x hx).bddAbove_range)
  refine ⟨φ ∘ ψ,hφ.comp hψ,H,hH,c,hc,?_⟩
  intro x hx
  exact tendsto_nhds_unique (cylinder_long_trace V k (t:=t ∘ φ ∘ ψ) hH hx)
    ((hl x hx).comp hψ.tendsto_atTop)

end P21481
