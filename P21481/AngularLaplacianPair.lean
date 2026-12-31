import P21481.ModelRadial
open Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A trace on the sphere and its angular Laplacian, computed by the
ambient Laplacian of the radially constant extension at radius one. -/
def AngularLaplacianPair (F G : C(sphere (0:E) 1,ℝ)) : Prop :=
  ∃ v : E → ℝ, ContDiffOn ℝ 2 v ({0}ᶜ : Set E) ∧
    (∀ θ : sphere (0:E) 1, ∀ r : ℝ, 0 < r → v (r • (θ:E)) = F θ) ∧
    ∀ θ : sphere (0:E) 1, G θ =
      ∑ i, fderiv ℝ (fderiv ℝ v) (θ:E) (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)

/-- Classical spherical harmonic separation and the adjoint eigenvalue
identity. See Dai and Xu, Spherical Harmonics, sections 1, 4 and 8.
Only functions on one sphere occur in this literature input. -/
def SphericalHarmonicSeparation (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ F : C(sphere (0:E) 1,ℝ), F ≠ 0 →
    ∃ (j : ℕ) (L : C(sphere (0:E) 1,ℝ) →L[ℝ] ℝ), L F ≠ 0 ∧
      ∀ U V, AngularLaplacianPair U V →
        L V = -((j:ℝ)*(j+(Module.finrank ℝ E:ℝ)-2))*L U

end P21481
