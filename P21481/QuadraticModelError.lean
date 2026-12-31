import P21481.RadialAnnulusQuadratic
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem quadratic_model_error {R D e p m k w Q η B : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hm : 0 < m) (hb : m ≤ B)
    (_hr : 0 ≤ R) (hs : B*R ≤ η/2)
    (hk : |k - p*m| ≤ η) (hd : D^2 ≤ R^2) (he : |D^2-e^2| ≤ 2*R*R^2)
    (hw : w = k/2*D^2 + m/2*(R^2-D^2)) (hq : Q = m/2*(R^2-(1-p)*e^2)) :
    |w-Q| ≤ η*R^2 := by
  have h1 : |(k-p*m)*D^2| ≤ η*R^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg D)]
    exact mul_le_mul hk hd (sq_nonneg _) ((abs_nonneg _).trans hk)
  have h2 : |((1-p)*m)*(D^2-e^2)| ≤ η*R^2 := by
    have hn := mul_nonneg (sub_nonneg.mpr hp') hm.le
    rw [abs_mul,abs_of_nonneg hn]
    have hle : (1-p)*m ≤ B := by nlinarith
    exact (mul_le_mul hle he (abs_nonneg _) (hm.le.trans hb)).trans
      (by linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg R)])
  obtain ⟨hl,hu⟩ := abs_le.mp h1
  obtain ⟨hl',hu'⟩ := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith

theorem annular_second_variation {K p η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0:ℝ), ∀ s ∈ Icc (1/2:ℝ) 2, ∀ t ∈ Icc (1/2:ℝ) 2, dist t s < ρ →
      |p*(K*t^(p-1)) - p*(K*s^(p-1))| ≤ η := by
  let f := fun t : ℝ => p*(K*t^(p-1))
  have hf : ContinuousOn f (Icc (1/2:ℝ) 2) := by
    intro t ht
    have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    exact (continuousAt_const.mul (continuousAt_const.mul
      (continuousAt_id.rpow_const (.inl ht'.ne')))).continuousWithinAt
  obtain ⟨ρ,hρ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  refine ⟨ρ,hρ,?_⟩
  intro s hs t ht hd
  have hu := h t ht s hs hd
  rw [Real.dist_eq] at hu
  exact hu.le

end P21481
