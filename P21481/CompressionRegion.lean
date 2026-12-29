import P21481.NormalizedCompression
import P21481.ShearMass
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


/-- A single comparison region yields the uniform power inequality.
The measure comparison is used only on the two physical images. -/
theorem compression_from_region {D : Set E} {u : E → ℝ} {c C R η l : ℝ}
    {d n : ℕ} (hd : Module.finrank ℝ E = d) (hc : 0 < c) (hC : 0 < C)
    (hma : ∀ A ⊆ ball (0:E) R, MeasurableSet A →
      ENNReal.ofReal c * singularRadialMeasure μ A ≤ μ (slopeImage D u A) ∧
      μ (slopeImage D u A) ≤ ENNReal.ofReal C * singularRadialMeasure μ A)
    (he : 0 < η) (hl : 0 < l)
    (T L S : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    (hp : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    (hdet : volumeFactor S = η^d * l^n)
    {G : Set E} (ho : IsOpen G) (hg : G.Nonempty) (hz : (0:E) ∉ G)
    (hG : IsCompact (closure G)) (hD : closure G ⊆ T ⁻¹' D)
    (hS : MapsTo S (closure G) (T ⁻¹' D))
    (ha : T '' G ⊆ ball (0:E) R) (hb : T '' (S '' G) ⊆ ball (0:E) R)
    (hs : ∀ x ∈ G, ‖T (S x)‖ ≤ (2*η*l)*‖T x‖)
    (b : E) (a : ℝ)
    (hV : ConvexOn ℝ (T ⁻¹' D) (fun x => u (T x) / t))
    (hv : ContinuousOn (fun x => u (T x) / t) (closure G))
    (hi : ∀ x ∈ G, u (T x)/t < u (T (S x))/t + ⟪b,x⟫ + a)
    (hwall : ∀ x ∈ frontier G, u (T (S x))/t + ⟪b,x⟫ + a ≤ u (T x)/t) :
    (c * (η^d)^2 / (C*(2*η)^(d-1))) * l^(2*n) ≤ l^(d-1) := by
  have hTo : IsOpenMap T := T.toContinuousLinearEquiv.toHomeomorph.isOpenMap
  have hSo : IsOpenMap S := S.toContinuousLinearEquiv.toHomeomorph.isOpenMap
  have H := normalized_compression μ T L S ht hp ho hg hz (isBounded_ball.subset ha)
    (by positivity : 0 < 2*η*l) hs hc hC
    (hma _ hb (hTo _ (hSo _ ho)).measurableSet).1 (hma _ ha (hTo _ ho).measurableSet).2
    (shear_mass μ S b a ho hG hD hS hV hv hi hwall)
  rw [hd,hdet] at H
  have hd1 : 1 ≤ d := hd ▸ (Module.finrank_pos (R:=ℝ) (M:=E))
  exact compression_power hd1 hC he hl H
end P21481
