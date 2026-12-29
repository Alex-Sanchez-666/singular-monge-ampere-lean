import P21481.InverseConstruction
import P21481.RayDensityBounds
import P21481.RayDensitySmooth
import P21481.RayShape
import P21481.RayNormals
open MeasureTheory
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Proposition pr:ray with vertical unit vector e and dimension a+3. -/
theorem ray_realization {a : ℕ} (ha : 0 < a) (hd : Module.finrank ℝ E = a+3)
    (he : ‖e‖ = 1) :
    let X := rayDomain e a
    let u := supportConjugate X (rayH e a)
    let p := inverseDensity μ (rayF e a) (rayJ e a)
    RealizedTransport μ X (rayH e a) (rayF e a) p ∧
      IsOpen X ∧ Convex ℝ X ∧ Bornology.IsBounded X ∧ StrictConvex ℝ (closure X) ∧
      ContDiffOn ℝ ⊤ p X ∧ (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ y ∈ X, c ≤ p y ∧ p y ≤ C) ∧
      outerNormals X (gradient u 0) = missingRay e ∧
      Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient u 0))) = 1 ∧
      gradient (dualBall u) '' X = ball (0:E) 1 \ missingRay e := by
  intro X u p
  have hX : X ⊆ {z | 0 < ⟪e,z⟫} := fun _ hz => hz.1
  have hen : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  have hk : Submodule.span ℝ (missingRay e) ≠ ⊤ := by
    intro h
    have hh : Module.finrank ℝ (Submodule.span ℝ (missingRay e)) = 1 := by
      rw [missingRay_span,finrank_span_singleton hen]
    rw [h,finrank_top,hd] at hh
    omega
  have hcov : ∀ᵐ x ∂rankLaw μ, x ∈ rayF e a '' X := by
    apply rank_coverage_off_subspace μ _ hk
    intro x hx hn
    rw [rayF_image ha he]
    exact ⟨hx,fun h => hn (Submodule.subset_span h)⟩
  obtain ⟨c,C,hc,hcC,hb⟩ := ray_density_bounds μ ha hd he
  have hreal : RealizedTransport μ X (rayH e a) (rayF e a) p :=
    realize_inverse_potential μ (rayDomain_open e a) (rayDomain_convex ha he)
      (rayDomain_bounded ha he) (by simp [rayH,rayMono])
      (fun _ hz => (rayMono_pos hz.1 _ _).le) (fun _ hz => (rayH_deriv a hz.1).differentiableAt)
      (fun _ hz => rayH_support a (fun _ hw => hw.1) hz.1)
      (fun _ hz => rayF_deriv a hz.1) ((rayF_injective e a).mono hX)
      (fun _ hz => mem_ball_zero_iff.mpr hz.2) hcov hc hcC (fun z hz => hb z hz.1)
  refine ⟨hreal,rayDomain_open e a,rayDomain_convex ha he,rayDomain_bounded ha he,
    rayDomain_strict ha he,(ray_density_smooth μ hd he).mono hX,
    ⟨c,C,hc,hcC,fun z hz => hb z hz.1⟩,?_⟩
  obtain ⟨_,_,_,_,_,_,hg,_,_,hi⟩ := hreal
  change gradient u 0 = 0 at hg
  rw [hg,rayDomain_normals ha he,missingRay_span,finrank_span_singleton hen]
  exact ⟨rfl,rfl,hi.trans (rayF_image ha he)⟩
end P21481
