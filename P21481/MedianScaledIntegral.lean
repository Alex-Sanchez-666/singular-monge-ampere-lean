import P21481.MedianDensityChange
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


theorem median_scaled_integral {p : E → ℝ} (hp : AEMeasurable p μ)
    (hn : ∀ᵐ y ∂μ, 0 ≤ p y) (m : E) {s : ℝ} (hs : 0 < s)
    {B : Set E} (hB : MeasurableSet B) :
    (∫ x in (fun y => m+s • y) ⁻¹' B, p (m+s • x) ∂μ) =
      (μ.withDensity (fun y => ENNReal.ofReal (p y))).real B / s^Module.finrank ℝ E := by
  let d := Module.finrank ℝ E
  let g := fun x : E => B.indicator (fun _ => (1:ℝ)) (m+s • x)
  have hd : 0 < d := Module.finrank_pos
  have he := median_density_change (d:=d) rfl hp hn m
    (show 0 < s^d by positivity) g
  rw [Real.pow_rpow_inv_natCast hs.le hd.ne'] at he
  have hleft : (fun y : E => g (s⁻¹ • (y-m))) = B.indicator (fun _ => (1:ℝ)) := by
    funext y
    simp [g,smul_inv_smul₀ hs.ne']
  have hright : (fun x : E => p (m+s • x)*g x) =
      ((fun y : E => m+s • y) ⁻¹' B).indicator (fun x => p (m+s • x)) := by
    funext x
    by_cases h : m+s • x ∈ B <;> simp [g,h]
  rw [hleft,integral_indicator hB,setIntegral_const,smul_eq_mul,mul_one,hright] at he
  have hm : MeasurableSet ((fun y : E => m+s • y) ⁻¹' B) := hB.preimage (by fun_prop)
  rw [integral_indicator hm] at he
  exact he.symm
end P21481
