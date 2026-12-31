import P21481.BodyGainCoordChange
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem strict_polar_scale (μ : Measure E) [μ.IsAddHaarMeasure]
    (T L : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    (hp : ∀ x y, ⟪L y,T x⟫ = t * ⟪y,x⟫) {K A : NonemptyCompacts E}
    (hk : (A : Set E) = L ⁻¹' (K : Set E)) (v : ℝ)
    {u : E → ℝ} {ν σ : Measure E}
    (hν : ∀ S, MeasurableSet S → ν S = μ (slopeImage univ u S))
    (hσ : ∀ S, MeasurableSet S → σ S = μ (slopeImage univ (fun z => u (T z) / t) S)) :
    ν {x | bodyGain K x 0 < t*v} =
      ENNReal.ofReal (volumeFactor L) * σ {x | bodyGain A x 0 < v} := by
  have he : {x | bodyGain K x 0 < t*v} = T '' {x | bodyGain A x 0 < v} := by
    ext x
    obtain ⟨y,rfl⟩ := T.surjective x
    change bodyGain K (T y) 0 < t*v ↔ _
    rw [bodyGain_coord_change T L ht hp hk,mul_lt_mul_iff_right₀ ht]
    constructor
    · exact fun hy => ⟨y,hy,rfl⟩
    rintro ⟨z,hz,heq⟩
    exact T.injective heq ▸ (show bodyGain A z 0 < v from hz)
  rw [hν _ (measurableSet_lt (bodyGain_rank_continuous K 0).measurable measurable_const),
    hσ _ (measurableSet_lt (bodyGain_rank_continuous A 0).measurable measurable_const),
    he,slope_volume_transform μ T L ht hp,preimage_univ]

end P21481
