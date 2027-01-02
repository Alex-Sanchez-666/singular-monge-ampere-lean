import P21481.SectionDepthContacts
import P21481.SectionSlopeDepth
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a b : ℝ}

theorem section_uniform_depth (hR : 0 < R) (b : ℝ) :
    ∃ M > (0:ℝ), ∀ (z : E) (D : Set E) (u ρ : E → ℝ), IsOpen D →
      D ⊆ ball z R → ZeroBoundaryConvex D u → (∀ y ∈ D, ρ y ≤ b) →
      μ (slopeImage D u D) = (∫⁻ y in D, ENNReal.ofReal (ρ y) ∂μ) →
      ∀ x ∈ D, -M ≤ u x ∧ u x ≤ 0 := by
  let B := ENNReal.ofReal b * μ (ball (0:E) R)
  obtain ⟨L,hL,hl⟩ := dir_large_ball μ (ENNReal.toReal_nonneg (a:=B))
  refine ⟨2*R*L,by positivity,?_⟩
  intro z D u f ho hout hu hf hm y hy
  refine ⟨?_,zero_dirichlet_nonpos μ (alexandrov_zero_comparison_proved μ)
    ho (isBounded_ball.subset hout) hu y hy⟩
  by_contra! hd
  have he : μ (ball (0:E) L) ≤ B := calc
    _ ≤ μ (slopeImage D u D) := measure_mono (section_depth_contacts hu hout hy hL hd)
    _ = _ := hm
    _ ≤ ∫⁻ _ in D, ENNReal.ofReal b ∂μ :=
      setLIntegral_mono' ho.measurableSet (fun w hw => ENNReal.ofReal_le_ofReal (hf w hw))
    _ ≤ B := by
      rw [setLIntegral_const]
      exact mul_le_mul_of_nonneg_left ((measure_mono hout).trans_eq (μ.addHaar_ball_center z R)) bot_le
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top) he
  rw [measureReal_def] at hl
  linarith
end P21481
