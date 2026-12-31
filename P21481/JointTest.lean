import P21481.HomogeneousPairAE
import P21481.PolarUnit
import P21481.SingularPolar
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def jointTest (K : NonemptyCompacts E) (d : ℕ) (F : ℝ × E → ℝ≥0∞)
    (x : E) : ℝ≥0∞ :=
  let θ := polarUnit x
  let h := bodyGain K θ 0
  if 0 < h then F ((‖x‖ / ((d+1:ℝ) / h)) ^ ((d:ℝ)⁻¹),θ) else 0

theorem jointTest_measurable (K : NonemptyCompacts E) (d : ℕ)
    {F : ℝ × E → ℝ≥0∞} (hf : Measurable F) : Measurable (jointTest K d F) := by
  have hu : Measurable (polarUnit : E → E) := by unfold polarUnit; fun_prop
  have hh : Measurable (fun x => bodyGain K (polarUnit x) 0) :=
    (bodyGain_rank_continuous K 0).measurable.comp hu
  unfold jointTest
  exact Measurable.ite (measurableSet_lt measurable_const hh)
    (hf.comp (((measurable_norm.div (measurable_const.div hh)).pow_const _).prodMk hu))
    measurable_const

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem jointTest_recover (K : NonemptyCompacts E) {d : ℕ} (hd : 0 < d)
    (F : ℝ × E → ℝ≥0∞) {x : E} {ρ : ℝ} (hp : 0 < ρ)
    (hh : 0 < bodyGain K (polarUnit x) 0)
    (he : ‖x‖ = (d+1:ℝ) * ρ^d / bodyGain K (polarUnit x) 0) :
    jointTest K d F x = F (ρ,polarUnit x) := by
  have h : ‖x‖ / ((d+1:ℝ) / bodyGain K (polarUnit x) 0) = ρ^d := by
    rw [he]
    field_simp
  unfold jointTest
  dsimp only
  simp only [hh, ↓reduceIte,h,Real.pow_rpow_inv_natCast hp.le hd.ne']

end P21481
