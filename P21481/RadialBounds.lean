import P21481.Comparison
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open MeasureTheory Metric Filter Topology Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Away from zero the singular radial density is locally bounded above
and below by strictly positive constants. -/
theorem radial_local_bounds {e : E} (he : e ≠ 0) :
    ∃ r m M : ℝ, 0 < r ∧ 0 < m ∧ 0 < M ∧
      ∀ A : Set E, MeasurableSet A → A ⊆ closedBall e r →
        ENNReal.ofReal m * μ A ≤ singularRadialMeasure μ A ∧
        singularRadialMeasure μ A ≤ ENNReal.ofReal M * μ A := by
  let d := (Module.finrank ℝ E : ℝ)
  let f := fun x : E => (d * μ.real (ball (0:E) 1))⁻¹ * ‖x‖ ^ (1-d)
  have hc : ContinuousAt f e := by
    exact continuousAt_const.mul (continuousAt_id.norm.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr he)))
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hm : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  have hp : 0 < f e := mul_pos (inv_pos.mpr (mul_pos hd hm))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr he) _)
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.preimage_mem_nhds (Ioo_mem_nhds (half_lt_self hp) (lt_add_one (f e))))
  refine ⟨r,f e/2,f e+1,hr,half_pos hp,by positivity,?_⟩
  intro A hA hs
  change _ ≤ μ.withDensity (fun x => ENNReal.ofReal (f x)) A ∧
    μ.withDensity (fun x => ENNReal.ofReal (f x)) A ≤ _
  rw [withDensity_apply _ hA,← setLIntegral_const,← setLIntegral_const]
  exact ⟨setLIntegral_mono' hA (fun x hx => ENNReal.ofReal_le_ofReal (hb (hs hx)).1.le),
    setLIntegral_mono' hA (fun x hx => ENNReal.ofReal_le_ofReal (hb (hs hx)).2.le)⟩
end P21481
