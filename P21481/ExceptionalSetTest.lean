import P21481.ProjectedTestSqueeze
open MeasureTheory Set
open scoped ENNReal
namespace P21481
variable {X : Type*} [MeasurableSpace X]

theorem exceptional_set_test_bound (ν : Measure X) {A B : Set X}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hm : ν A = 1)
    {ε M : ℝ} (he : 0 < ε) (hM : 0 ≤ M) (hs : ν B ≤ ENNReal.ofReal ε)
    (f g : X → ℝ) (hg : Measurable g)
    (hz : ∀ x ∉ A, f x = 0) (hf : ∀ x, f x ≤ M)
    (h : ∀ x ∈ A, x ∉ B → f x ≤ g x + ε) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤
      (∫⁻ x, ENNReal.ofReal (g x) ∂ν) + ENNReal.ofReal ((1+M)*ε) := by
  let E := A.indicator (fun _ => ENNReal.ofReal ε)
  let F := B.indicator (fun _ => ENNReal.ofReal M)
  have hu : ∀ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (g x) + (E x + F x) := by
    intro x
    by_cases hx : x ∈ A
    · by_cases hy : x ∈ B
      · exact (ENNReal.ofReal_le_ofReal (hf x)).trans (by
          simp only [F,indicator_of_mem hy]; exact le_add_left (le_add_left le_rfl))
      apply (ENNReal.ofReal_le_ofReal (h x hx hy)).trans
      simp only [E,F,indicator_of_mem hx,indicator_of_notMem hy,add_zero]
      exact ENNReal.ofReal_add_le
    simp [hz x hx]
  apply (lintegral_mono hu).trans
  rw [lintegral_add_left hg.ennreal_ofReal,lintegral_add_left (show Measurable E from
    measurable_const.indicator ha)]
  unfold E F
  rw [lintegral_indicator ha,lintegral_indicator hb,setLIntegral_const,setLIntegral_const,hm,
    mul_one,add_mul,one_mul,ENNReal.ofReal_add he.le (mul_nonneg hM he.le),ENNReal.ofReal_mul hM]
  exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs bot_le))
end P21481
