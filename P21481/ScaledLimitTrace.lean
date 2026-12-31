import P21481.UnitLimitTrace
import P21481.UndoDilationSecond
import P21481.EntireDilation
import P21481.TangentModel
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem scaled_limit_trace (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderModulus E)
    (hd : 1 < Module.finrank ℝ E) {u : ℕ → EntirePotential μ} {Z : E → ℝ} {a ε : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ i, 0 < a i)
    (ht : Tendsto (fun i => ε i / a i) atTop (𝓝 0))
    (he : ∀ i, 0 ≤ ε i) (hu : ∀ i, (u i).Pinched (ε i)) :
    let d := Module.finrank ℝ E
    let κ := 1+(d:ℝ)⁻¹
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    (∀ i y, |(u i).f y - W y| ≤ a i * ‖y‖^κ) →
    (∀ y ≠ (0:E), Tendsto (fun i => ((u i).f y - W y)/a i) atTop (𝓝 (Z y))) →
    ∀ r > (0:ℝ), ∀ θ : E, ‖θ‖ = 1 → ContDiffAt ℝ 2 Z (r • θ) ∧
      (∑ i, lineSecond Z (r • θ) (stdOrthonormalBasis ℝ E i)) +
      ((d:ℝ)-1)*lineSecond Z (r • θ) θ = 0 := by
  intro d κ W hb hz r hr θ hθ
  have hd' : 0 < d := by unfold d; omega
  have hk : 0 < κ := by unfold κ; positivity
  let t := r^((d:ℝ)⁻¹)
  have htp : 0 < t := by unfold t; positivity
  have htr : t^d = r := Real.rpow_inv_natCast_pow hr.le hd'.ne'
  let K := t^d*t
  have hK : 0 < K := by unfold K; positivity
  choose v hv hf using fun i => entire_dilation μ (hu i) htp
  have hdiff (i : ℕ) (y : E) : (v i).f y - W y =
      ((u i).f (r • y) - W (r • y))/K := by
    have hw : W y = W ((t^d) • y)/K :=
      congrFun (tangent_model hd' htp (μ.real (ball (0:E) 1))).symm y
    rw [hf,hw,← htr]
    exact (sub_div _ _ _).symm
  let F := fun y : E => Z (r • y)/K
  have hl (i : ℕ) (y : E) (hy : y ∈ ball θ (1/4)) :
      |(v i).f y - W y| ≤ 2^κ*a i := by
    rw [hdiff,abs_div,abs_of_pos hK,div_le_iff₀ hK]
    apply (hb i (r • y)).trans
    have hq : ‖r • y‖^κ = K*‖y‖^κ := by rw [← htr]; exact critical_scale hd' htp y
    rw [hq,show (2:ℝ)^κ*a i*K = a i*(K*2^κ) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (sphere_annular_ball hθ y hy).2.le hk.le) hK.le) (hp i).le
  have hlim (y : E) (hy : y ≠ 0) :
      Tendsto (fun i => ((v i).f y - W y)/a i) atTop (𝓝 (F y)) := by
    apply ((hz _ (smul_ne_zero hr.ne' hy)).div_const K).congr
    intro i
    rw [hdiff,div_right_comm]
  obtain ⟨hc,h⟩ := unit_limit_trace μ dir cmp reg sch hd ha hp ht he hv hθ
    (K := 2^κ) (by positivity) hl hlim
  obtain ⟨hc',hh⟩ := undo_dilation_second (Z := Z) hr hK hc (fun _ => rfl)
  refine ⟨hc',?_⟩
  simp_rw [hh]
  rw [← Finset.mul_sum,mul_left_comm ((d:ℝ)-1),← mul_add,h,mul_zero]

end P21481
