import P21481.ScaledDualCylinder
import P21481.SplitLongProfiles
import P21481.CylinderLongProfiles
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

variable [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem two_scales_at_infinity
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : Module.finrank ℝ E = d)
    (hw : AlexandrovWeakContinuity (volume : Measure E))
    (u : EntirePotential (volume : Measure E)) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure volume)
    (v : EntirePotential (volume : Measure E)) (hv : v.Pinched 0)
    {b : ℝ} (hb : 0 < b) (he : u.f = b • v.f)
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames v.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : 2 ≤ k.val)
    (hs : AxisSplitting v.f L p k) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = k.val ∧
      Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection) ∧
      let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)
      IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
      closure (dualEffective u.f) = (V : Set E) + Vᗮ.subtype '' J ∧
      TendstoLocallyUniformly (cylinderPotential V u.f k.val)
        (cylinderProfile V J k.val D) atTop := by
  obtain ⟨V,hV,hlim,hprof⟩ := split_long_profiles alex bl bm' bm hd hw v L a hf p k hs hv hk
  obtain ⟨W,_,hW,hj,hc,hi,_,hdom,_⟩ :=
    dual_cylinder volume hd v (hv.mono (by norm_num)) L a hf p k hk hs
  have eq : W = V := by
    have h := tendsto_nhds_unique hW hlim
    ext x
    rw [← W.starProjection_eq_self_iff,h,V.starProjection_eq_self_iff]
  subst W
  have hK := scaled_dual_cylinder V v.f hb hj hc hi hdom
  rw [← he] at hK
  obtain ⟨h1,h2,h3,h4⟩ := hK
  refine ⟨V,hV,hlim,h1,h2,h3,h4,cylinder_limit_of_long_profiles hw V hV hk u hD hu ?_ h1 h2 h3⟩
  intro t ht ht'
  obtain ⟨φ,hφ,c,hc',hl⟩ := hprof t ht ht'
  refine ⟨φ,hφ,b*c,mul_pos hb hc',?_⟩
  intro x hx
  simp only [he,Pi.smul_apply,smul_eq_mul,mul_div_assoc,mul_assoc]
  exact (hl x hx).const_mul b

end P21481
