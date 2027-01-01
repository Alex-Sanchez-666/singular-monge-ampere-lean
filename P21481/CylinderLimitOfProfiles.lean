import P21481.CylinderLimitUnique
import P21481.RealLocalLimitSubsequences
import P21481.CylinderExactSplit
import P21481.ModelRadialMass
import P21481.NormalizeDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem cylinder_limit_of_profiles (hw : AlexandrovWeakContinuity (volume : Measure E))
    (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k) (hk : 2 ≤ k)
    (u : EntirePotential (volume : Measure E)) {d : ℝ} (hd : 0 < d)
    (hu : u.ν = ENNReal.ofReal d • singularRadialMeasure volume)
    (hsub : ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → Tendsto t atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ H : E → ℝ,
        TendstoLocallyUniformly (fun i => cylinderPotential V u.f k (t (φ i))) H atTop ∧
        ∃ c > (0:ℝ), ∀ x ∈ V, H x = c * ‖x‖ ^ (1+1/(k:ℝ))) :
    let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)
    IsCompact J → Convex ℝ J → (interior J).Nonempty →
      TendstoLocallyUniformly (cylinderPotential V u.f k) (cylinderProfile V J k d) atTop := by
  intro J hj hconv hi
  apply real_local_limit_subsequences
  intro t hp ht
  obtain ⟨φ,hφ,H,hH,c,hc,hl⟩ := hsub t hp ht
  refine ⟨φ,?_⟩
  have he := cylinder_limit_unique hw V hv hk u hd hu (t:=t ∘ φ)
    (fun i => hp (φ i)) (ht.comp hφ.tendsto_atTop) hH hc hl hj hconv hi
  rw [he] at hH
  exact hH

end P21481
