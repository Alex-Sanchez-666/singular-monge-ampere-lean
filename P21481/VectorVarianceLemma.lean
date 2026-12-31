import P21481.ProjectionEnergy
import P21481.AeDiffTest
import P21481.InverseZeroNonneg
import P21481.VarianceLemma
import P21481.AeDiffConvexInterior
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The variance estimate for a rectangular Jacobian, including trivial spaces. -/
theorem vector_variance_lemma (bl : ScalarBrascampLieb μ)
    {D : Set E} {w : E → ℝ≥0∞} {V : E → ℝ} {Z : E → F}
    (ho : IsOpen D) (hv : ConvexOn ℝ D V) (hw : Measurable w)
    (hz : ∀ x ∉ D, w x = 0) (hpos : ∀ x ∈ D, 0 < w x ∧ w x ≠ ∞)
    (hl : ConcaveOn ℝ D (fun x => Real.log (w x).toReal))
    (hb : ∃ R : ℝ, ∀ x ∈ D, ‖Z x‖ ≤ R) (ht : LocallyLipschitzOn D Z)
    (H : E → E →L[ℝ] E)
    (he : ∀ᵐ x ∂μ.restrict D, SecondExpansion V x (gradient V x) (H x) ∧
      ∀ v ≠ 0, 0 < ⟪H x v,v⟫)
    (hm : (∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂μ.withDensity w) ≠ ∞)
    (π : Measure E) [IsProbabilityMeasure π] (c : ℝ≥0∞)
    (hπ : π = c • (μ.withDensity w).withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) :
    (∫⁻ x, ENNReal.ofReal (‖Z x - ∫ y, Z y ∂π‖^2) ∂π) ≤
      ∫⁻ x, ENNReal.ofReal (LinearMap.trace ℝ F ((fderiv ℝ Z x).toLinearMap.comp
        ((shiftedInverse (H x).toLinearMap 0).comp (LinearMap.adjoint (fderiv ℝ Z x).toLinearMap)))) ∂π := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    have hc : Z = fun _ => Z 0 := funext fun x => congrArg Z (Subsingleton.elim x 0)
    rw [hc]
    simp
  | inr h =>
    let : MeasurableSpace F := borel F
    let : BorelSpace F := ⟨rfl⟩
    obtain ⟨u,hu⟩ := exists_ne (0:E)
    let e := ‖u‖⁻¹ • u
    have he' : ‖e‖ = 1 := by unfold e; rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    let ρ := fun x => ENNReal.ofReal (Real.exp (-V x))
    have hs := density_support μ ho.measurableSet hz
    have hsp : ∀ᵐ x ∂π, x ∈ D := hπ.symm ▸ normalized_support hs ρ c
    have transfer (p : E → Prop) (hp : ∀ᵐ x ∂μ.restrict D, p x) : ∀ᵐ x ∂π, p x := by
      have hd : μ.withDensity w ≪ μ.restrict D := by
        conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hs]
        exact (withDensity_absolutelyContinuous μ w).restrict D
      rw [hπ]
      exact normalized_support (D := {x | p x}) (hd.ae_le hp) ρ c
    have hd : ∀ᵐ x ∂π, DifferentiableAt ℝ Z x := by
      apply transfer
      rw [ae_restrict_iff' ho.measurableSet]
      exact ae_diff_test μ ho ht
    have hp := transfer _ he
    obtain ⟨M,hM⟩ := hb
    have hZ := continuous_on_ae ho hsp ht.continuousOn
    have hi : Integrable Z π := (integrable_const M).mono' hZ.aestronglyMeasurable (hsp.mono hM)
    let J := fun x => (fderiv ℝ Z x).toLinearMap
    let T := fun x => shiftedInverse (H x).toLinearMap 0
    let m := ∫ y, Z y ∂π
    let A := fun (a : F) x => ENNReal.ofReal (⟪a,Z x - m⟫^2)
    let B := fun (a : F) x => ENNReal.ofReal ⟪LinearMap.adjoint (J x) a,T x (LinearMap.adjoint (J x) a)⟫
    have bound (a : F) : (∫⁻ x, A a x ∂π) ≤ ∫⁻ x, B a x ∂π := by
      let R := (innerSL ℝ a).smulRight e
      have hr : LocallyLipschitzOn D (R ∘ Z) := by
        intro x hx
        obtain ⟨K,U,hu,hlip⟩ := ht hx
        exact ⟨_,U,hu,R.lipschitzWith.comp_lipschitzOnWith hlip⟩
      have hb' : ∃ r : ℝ, ∀ x ∈ D, ‖(R ∘ Z) x‖ ≤ r :=
        ⟨‖R‖ * M,fun x hx => (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _))⟩
      refine le_trans ?_ ((variance_lemma μ bl ho hv hw hz hpos hl hb' hr H he hm π c hπ).trans ?_)
      · apply le_of_eq
        apply lintegral_congr
        intro x
        simp only [Function.comp_apply,R.integral_comp_comm hi,← map_sub,A,m]
        simp [R,norm_smul,he',Real.norm_eq_abs]
      · apply lintegral_mono_ae
        filter_upwards [hd] with x hx
        apply le_of_eq
        apply congrArg ENNReal.ofReal
        apply projection_energy a e he' (J x) (T x)
        intro v
        rw [(R.hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
        rfl
    let b := stdOrthonormalBasis ℝ F
    have ha (a : F) : AEMeasurable (A a) π :=
      (((innerSL ℝ a).continuous.measurable.comp_aemeasurable
        (hZ.sub aemeasurable_const)).pow_const 2).ennreal_ofReal
    calc
      _ = ∫⁻ x, ∑ i, A (b i) x ∂π := lintegral_congr fun x => coordinate_norm_sum b (Z x - m)
      _ = ∑ i, ∫⁻ x, A (b i) x ∂π := lintegral_finsetSum' _ (fun i _ => ha (b i))
      _ ≤ ∑ i, ∫⁻ x, B (b i) x ∂π := Finset.sum_le_sum fun i _ => bound (b i)
      _ ≤ ∫⁻ x, ∑ i, B (b i) x ∂π := sum_lintegral_le π _ (fun i => B (b i))
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [hp] with x hx
        exact (rectangular_trace_sum b (J x) (T x) (inverse_zero_nonneg _ hx.2)).le

end P21481
