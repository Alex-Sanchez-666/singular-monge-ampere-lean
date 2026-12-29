import P21481.CartesianComparison
import P21481.NormalizedPolar
open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

open scoped Pointwise

/-- The two representations in eq:polar on every Borel test set.
The moment in the prefactor cancels the angular normalization. -/
theorem cartesian_eq_polar (T L B : E ≃ₗ[ℝ] E) {s t : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hT : ∀ x : E, T x = t • L.symm x)
    (hBT : ∀ x : E, B (T x) = s • x) {A : Set E} (hA : MeasurableSet A) :
    ENNReal.ofReal (t / volumeFactor L ^ 2) * cartesianIntegral μ L A =
      ENNReal.ofReal (s / volumeFactor L) * (sphereFactor μ *
        ∫⁻ θ, ENNReal.ofReal (‖B (θ:E)‖⁻¹) *
          ∫⁻ r in Ioi (0:ℝ), A.indicator (1 : E → ℝ≥0∞)
            (r • (‖B (θ:E)‖⁻¹ • B (θ:E))) ∂volume ∂μ.toSphere) := by
  have he : T.symm ⁻¹' A = t • (L ⁻¹' A) := by
    ext x
    obtain ⟨y,rfl⟩ := T.surjective x
    rw [mem_preimage,T.symm_apply_apply,hT]
    constructor
    · intro hy
      exact mem_smul_set.mpr ⟨L.symm y,by simpa using hy,rfl⟩
    intro hx
    obtain ⟨z,hz,he⟩ := mem_smul_set.mp hx
    have hh := congrArg (fun w : E => t⁻¹ • w) he
    simp only [inv_smul_smul₀ ht.ne'] at hh
    subst z
    simpa using hz
  have hp := normalized_polar_integral μ T B hs hBT _ (measurable_one.indicator hA)
  have hm : MeasurableSet (T.symm ⁻¹' A) :=
    hA.preimage T.symm.toContinuousLinearEquiv.continuous.measurable
  have hi (x : E) : A.indicator (1 : E → ℝ≥0∞) (T.symm x) =
      (T.symm ⁻¹' A).indicator (1 : E → ℝ≥0∞) x := by
    by_cases hx : T.symm x ∈ A <;> simp [indicator,mem_preimage,hx]
  simp_rw [hi,mul_assoc (ENNReal.ofReal s)] at hp
  rw [lintegral_indicator_one hm,he,radial_cartesian μ L ht hA,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hp
  have hv := volumeFactor_pos L
  have hh := congrArg (fun q => ENNReal.ofReal (volumeFactor L)⁻¹ * q) hp
  rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow,ENNReal.ofReal_mul ht.le,
    ENNReal.ofReal_mul hs.le,ENNReal.ofReal_pow (inv_pos.mpr hv).le,pow_two]
  apply Eq.trans _ (hh.trans ?_) <;> ac_rfl
end P21481
