import P21481.TwoScalesAtInfinity
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

variable [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Two scales in the split branch. The axes are measured after dividing
the potential by the positive d-th root of the density. -/
theorem cylinder_corollary
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : Module.finrank ℝ E = d)
    (hw : AlexandrovWeakContinuity (volume : Measure E))
    (u : EntirePotential (volume : Measure E)) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure volume)
    (k : Fin d) (hk : 2 ≤ k.val) :
    let f := (D^(1/(d:ℝ)))⁻¹ • u.f
    ∀ (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E), SectionFrames f L a →
    ∀ p : ∀ t, PrincipalFrame (L t) d, AxisSplitting f L p k →
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = k.val ∧
      Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection) ∧
      let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)
      IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
      closure (dualEffective u.f) = (V : Set E) + Vᗮ.subtype '' J ∧
      TendstoLocallyUniformly (cylinderPotential V u.f k.val)
        (cylinderProfile V J k.val D) atTop := by
  intro f L a hf p hs
  let b := D^(1/(d:ℝ))
  have hb : 0 < b := Real.rpow_pos_of_pos hD _
  have he : b^Module.finrank ℝ E = D := by
    unfold b
    rw [hd,← Real.rpow_mul_natCast hD.le,one_div_mul_cancel (by exact_mod_cast (NeZero.ne d)),Real.rpow_one]
  have hpin : u.PinchedAt D 0 := by
    intro S _
    simp [hu,Measure.smul_apply]
  obtain ⟨v,hv,heq⟩ := normalize_density hb he hpin
  have he' : f = v.f := by
    change b⁻¹ • u.f = v.f
    rw [heq,inv_smul_smul₀ hb.ne']
  rw [he'] at hf hs
  exact two_scales_at_infinity alex bl bm' bm hd hw u hD hu v hv hb heq L a hf p k hk hs

end P21481
