import P21481.NormalizeDensity
import P21481.MedianCompactImage
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


/-- Existence of the Alexandrov measure for finite convex potentials.
Gutiérrez and Figalli, as cited in introduction.tex at the definition of MA. -/
def EntireAlexandrovMeasure (μ : Measure E) : Prop :=
  ∀ f : E → ℝ, ConvexOn ℝ univ f → ∃ ν : Measure E, IsLocallyFiniteMeasure ν ∧
    ∀ A : Set E, MeasurableSet A → ν A = μ (slopeImage univ f A)

omit [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem contrast_extend_le {ν ρ : Measure E} [IsLocallyFiniteMeasure ν]
    (h : ∀ K : Set E, IsCompact K → ν K ≤ ρ K) {A : Set E} (ha : MeasurableSet A) :
    ν A ≤ ρ A := by
  by_contra! he
  obtain ⟨K,hs,hk,hl⟩ := ha.exists_lt_isCompact he
  exact hl.not_ge ((h K hk).trans (measure_mono hs))

theorem contrast_pinched {U : EntirePotential μ} [IsLocallyFiniteMeasure U.ν]
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (hd : δ ≤ 1/2)
    (h : ∀ K : Set E, IsCompact K →
      (1-δ)*b * U.ν.real K ≤ (singularRadialMeasure μ).real K ∧
      (singularRadialMeasure μ).real K ≤ (1+δ)*b * U.ν.real K) :
    U.PinchedAt b⁻¹ (2*δ) := by
  let ν := fun t : ℝ => ENNReal.ofReal b⁻¹ • (ENNReal.ofReal t • singularRadialMeasure μ)
  have hν (t : ℝ) : IsLocallyFiniteMeasure (ν t) := by
    constructor
    intro x
    refine ⟨ball (0:E) (‖x‖+1),isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)),?_⟩
    simp only [ν,Measure.smul_apply,smul_eq_mul,singularRadialMeasure_ball μ (by positivity : 0 < ‖x‖+1)]
    finiteness
  have he (t : ℝ) (ht : 0 ≤ t) (K : Set E) :
      (ν t).real K = b⁻¹ * (t * (singularRadialMeasure μ).real K) := by
    simp only [ν,Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ht,ENNReal.toReal_ofReal (inv_nonneg.mpr hb.le)]
  have hK (K : Set E) (hk : IsCompact K) :
      ν (1-2*δ) K ≤ U.ν K ∧ U.ν K ≤ ν (1+2*δ) K := by
    obtain ⟨hl,hu⟩ := h K hk
    have h0 : 0 ≤ 1-2*δ := by linarith
    have ht : 0 ≤ 1+2*δ := by positivity
    have hm : 0 ≤ b * U.ν.real K := mul_nonneg hb.le measureReal_nonneg
    have hfin (t : ℝ) : ν t K < ⊤ := by
      have := hν t
      exact hk.measure_lt_top
    have hf := hk.measure_lt_top (μ:=U.ν)
    constructor
    · apply (ENNReal.toReal_le_toReal (hfin _).ne hf.ne).mp
      change (ν _).real K ≤ U.ν.real K
      rw [he _ h0,inv_mul_le_iff₀ hb]
      apply (mul_le_mul_of_nonneg_left hu h0).trans
      nlinarith [mul_nonneg (show 0 ≤ δ+2*δ^2 by positivity) hm]
    apply (ENNReal.toReal_le_toReal hf.ne (hfin _).ne).mp
    change U.ν.real K ≤ (ν _).real K
    rw [he _ ht,le_inv_mul_iff₀ hb]
    apply le_trans _ (mul_le_mul_of_nonneg_left hl ht)
    nlinarith [mul_nonneg (show 0 ≤ δ-2*δ^2 by nlinarith) hm]
  intro S hS
  have := hν (1-2*δ)
  exact ⟨contrast_extend_le (ν:=ν (1-2*δ)) (ρ:=U.ν) (fun K hk => (hK K hk).1) hS,
    contrast_extend_le (ν:=U.ν) (ρ:=ν (1+2*δ)) (fun K hk => (hK K hk).2) hS⟩
end P21481
