import P21481.Transport
import P21481.PlaneLogInterval
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Measure Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

def thinCylinder (e : (ℝ × F) ≃L[ℝ] E) (a b s : ℝ) : Set E :=
  e '' (Ioo a b ×ˢ ball (0:F) s)

theorem thin_cylinder_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure F) [ν.IsAddHaarMeasure] (e : (ℝ × F) ≃L[ℝ] E)
    (hu : ∀ t z, ‖e (t,z)‖ ≤ |t| + ‖z‖) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ a b s : ℝ, 0 ≤ a → b+s ≤ 1 →
      rankLaw μ (thinCylinder e a b s) = c *
        ∫⁻ t in Ioo a b, ∫⁻ z in ball (0:F) s,
          ENNReal.ofReal (‖e (t,z)‖ ^ (1-(Module.finrank ℝ E:ℝ))) ∂ν := by
  let m := (volume : Measure ℝ).prod ν
  have : IsAddHaarMeasure (m.map e) := e.isAddHaarMeasure_map _
  let c : ℝ≥0∞ := addHaarScalarFactor μ (m.map e)
  have he : μ = c • m.map e := isAddLeftInvariant_eq_smul _ _
  have hc : 0 < c := ENNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)
  have hf : c ≠ ∞ := ENNReal.coe_ne_top
  let d := (Module.finrank ℝ E:ℝ)
  let K := (d * μ.real (ball (0:E) 1))⁻¹
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hk : 0 < K := inv_pos.mpr (mul_pos hd
    (ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top))
  refine ⟨ENNReal.ofReal K*c, ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hk).ne' hc.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf, ?_⟩
  intro a b s ha hb
  let A := thinCylinder e a b s
  have hA : MeasurableSet A := (e.toHomeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_ball)).measurableSet
  have hsub : A ⊆ ball 0 1 := by
    rintro _ ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
    apply mem_ball_zero_iff.mpr
    apply (hu t z).trans_lt
    rw [abs_of_pos (ha.trans_lt ht.1)]
    exact (add_lt_add ht.2 (mem_ball_zero_iff.mp hz)).trans_le hb
  have hpre : e ⁻¹' A = Ioo a b ×ˢ ball (0:F) s := Set.preimage_image_eq _ e.injective
  let f := fun x : E => ENNReal.ofReal (‖x‖ ^ (1-d))
  have hm : Measurable f := (measurable_norm.pow_const (1-d)).ennreal_ofReal
  have hs : rankLaw μ A = ENNReal.ofReal K * ∫⁻ x in A, f x ∂μ := by
    rw [rankLaw,Measure.restrict_apply hA,inter_eq_self_of_subset_left hsub,
      singularRadialMeasure,withDensity_apply _ hA,← lintegral_const_mul _ hm]
    exact lintegral_congr (fun x => ENNReal.ofReal_mul hk.le)
  rw [hs,mul_assoc]
  congr 1
  rw [he,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,
    setLIntegral_map hA hm e.continuous.measurable,hpre]
  exact congrArg (c * ·) (setLIntegral_prod (fun p : ℝ × F => f (e p))
    (hm.comp e.continuous.measurable).aemeasurable)

end P21481
