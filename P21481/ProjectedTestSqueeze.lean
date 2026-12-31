import P21481.SingularPolar
open MeasureTheory Filter Topology
open scoped ENNReal
namespace P21481
variable {X : Type*} [MeasurableSpace X]

theorem projected_test_squeeze (ρ σ : ℕ → Measure X) {ε : ℕ → ℝ}
    (he : Tendsto ε atTop (𝓝 0))
    (h : ∀ i, ENNReal.ofReal (1-ε i) • σ i ≤ ρ i ∧ ρ i ≤ ENNReal.ofReal (1+ε i) • σ i)
    (f : X → ℝ≥0∞) {a : ℝ≥0∞} (ha : Tendsto (fun i => ∫⁻ x, f x ∂σ i) atTop (𝓝 a)) :
    Tendsto (fun i => ∫⁻ x, f x ∂ρ i) atTop (𝓝 a) := by
  have aux {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 1)) :
      Tendsto (fun i => ∫⁻ x, f x ∂(ENNReal.ofReal (b i) • σ i)) atTop (𝓝 a) := by
    have hh := ENNReal.Tendsto.mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb)
      (Or.inl (by simp)) ha (Or.inr ENNReal.ofReal_ne_top)
    simpa only [lintegral_smul_measure,smul_eq_mul, Function.comp_apply, ENNReal.ofReal_one,one_mul] using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (aux (b:=fun i => 1-ε i) (by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub he))
    (aux (b:=fun i => 1+ε i) (by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add he)) ?_ ?_
  · exact fun i => lintegral_mono' (h i).1 le_rfl
  · exact fun i => lintegral_mono' (h i).2 le_rfl
end P21481
