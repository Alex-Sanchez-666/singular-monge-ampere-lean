import P21481.ThinHalf
import P21481.ThinRatio
import Mathlib.Analysis.InnerProductSpace.ProdL2

open MeasureTheory Measure Metric Set Filter Topology
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem thin_cylinder_example (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : WithLp 2 (ℝ × F) ≃ₗᵢ[ℝ] E) (hd : 2 ≤ Module.finrank ℝ E)
    (M : ℝ) (hM : 0 ≤ M) :
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ F).symm.trans L.toContinuousLinearEquiv
    let center := e (1/4,0)
    ∀ᶠ s : ℝ in 𝓝[>] 0, let A := thinCylinder e 0 (1/2) s
      M * (rankLaw μ).real ((fun x => (1/2:ℝ) • (x + center)) '' A) <
        (rankLaw μ).real A := by
  intro e center
  have hu (t : ℝ) (z : F) : ‖e (t,z)‖ ≤ |t| + ‖z‖ := by
    change ‖L (WithLp.toLp 2 (t,z))‖ ≤ _
    rw [L.norm_map]
    have h := norm_add_le (WithLp.toLp 2 (t,(0:F))) (WithLp.toLp 2 ((0:ℝ),z))
    simpa only [← WithLp.toLp_add,Prod.mk_add_mk,add_zero,zero_add,
      WithLp.norm_toLp_fst,WithLp.norm_toLp_snd,Real.norm_eq_abs] using h
  have hl (t : ℝ) (z : F) : |t| ≤ ‖e (t,z)‖ := by
    change |t| ≤ ‖L (WithLp.toLp 2 (t,z))‖
    rw [L.norm_map,← Real.norm_eq_abs]
    exact WithLp.norm_fst_le ℝ (WithLp.toLp 2 (t,z))
  filter_upwards [thin_non_doubling μ e hu hl hd M hM] with s hs
  dsimp only [center]
  rw [thin_half_image]
  exact hs

end P21481
