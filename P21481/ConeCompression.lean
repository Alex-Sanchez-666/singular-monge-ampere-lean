import P21481.CompressionRegion
import P21481.ConeRegion
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem compression_from_cone {D : Set E} {u : E → ℝ} {c C R η l : ℝ}
    {d n : ℕ} (hd : Module.finrank ℝ E = d) (hc : 0 < c) (hC : 0 < C)
    (hma : ∀ A ⊆ ball (0:E) R, MeasurableSet A →
      ENNReal.ofReal c * singularRadialMeasure μ A ≤ μ (slopeImage D u A) ∧
      μ (slopeImage D u A) ≤ ENNReal.ofReal C * singularRadialMeasure μ A)
    (he : 0 < η) (hl : 0 < l)
    (T L S : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    (hp : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    (hdet : volumeFactor S = η^d * l^n)
    {a e : E} {b v r : ℝ} (hen : ‖e‖ = 1) (hac : ‖a‖ ≤ r) (hb : 3*r < b) (hb1 : 1 ≤ b)
    (hdc : closedCone b v e ⊆ T ⁻¹' D) (hsc : MapsTo S (closedCone b v e) (T ⁻¹' D))
    (ha : T '' closedCone b v e ⊆ ball (0:E) R)
    (hsb : T '' (S '' closedCone b v e) ⊆ ball (0:E) R)
    (hs : ∀ x ∈ closedCone b v e, ‖T (S x)‖ ≤ (2*η*l)*‖T x‖) :
    let U := fun x => u (T x)/t
    let Q := T ⁻¹' D
    ConvexOn ℝ Q U → ContinuousOn U Q → (∀ z ∈ Q, 0 ≤ U z) →
    closedBall a 1 ⊆ sectionAt Q U 1 → sectionAt Q U 1 ⊆ closedBall a r →
    a + (8*b) • e ∈ sectionAt Q U v →
    (∀ x ∈ closedCone b v e, tiltedValue U a (S x) ≤ tiltedValue U a x/2 + 1 + ⟪e,x⟫) →
    (c * (η^d)^2 / (C*(2*η)^(d-1))) * l^(2*n) ≤ l^(d-1) := by
  intro U Q hcv hcont hn hi ho hstop hval
  obtain ⟨G,hG,hne,hz,hk,hcl,hlt,hwall⟩ :=
    cone_region hen hac hb hb1 hn hcont hi ho hstop S hdc hsc hval
  have hsub := (subset_closure (s:=G)).trans hcl
  exact compression_from_region μ hd hc hC hma he hl T L S ht hp hdet hG hne hz hk
    (hcl.trans hdc) (fun _ hx => hsc (hcl hx)) ((image_mono hsub).trans ha)
    ((image_mono (image_mono hsub)).trans hsb) (fun x hx => hs x (hsub hx))
    (shearTilt S a e b) (-1) hcv (hcont.mono (hcl.trans hdc)) hlt hwall
end P21481
