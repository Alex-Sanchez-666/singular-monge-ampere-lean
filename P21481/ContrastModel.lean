import P21481.MedianRigidity
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

variable [NeZero (Module.finrank ℝ E)]

theorem contrast_model
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let ω := μ.real (ball (0:E) 1)
    ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ b > (0:ℝ), ∀ δ ∈ Icc (0:ℝ) e,
      ∀ U : EntirePotential μ, U.PinchedAt b⁻¹ (2*δ) →
      (∃ L > (0:ℝ), ∀ z, U.f z ≤ L*‖z‖^(1+1/(d:ℝ))) →
      ∀ x ∈ sphere (0:E) 1, ∀ y ∈ slopes univ U.f x,
        ‖((b*ω)^((d:ℝ)⁻¹)) • y - x‖ ≤ C*δ := by
  intro d ω
  have hw : 0 < ω := ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  obtain ⟨e,he,C,hC,h⟩ := liouville μ dir cmp reg sch modulus spec ae be alex bl bm' bm hd
  let t := (d:ℝ)⁻¹
  refine ⟨e/2,by positivity,2*C*ω^t,by positivity,?_⟩
  rintro b hb δ ⟨hδ,hd'⟩ U hu ⟨L,_,hl⟩ x hx y hy
  have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx' := norm_ne_zero_iff.mp (show ‖x‖ ≠ 0 by rw [hn]; norm_num)
  have hA := (h b⁻¹ (by positivity) (2*δ) ⟨by positivity,by linarith⟩ U hu).1.resolve_right
    (critical_growth_excludes_fast U.convex U.nonneg hl)
  let c := (b⁻¹)^t
  let H := (b*ω)^t
  let W := modelRadial (E:=E) d ω
  have hg : gradient (c • W) x = c • gradient W x := by
    have hh := (model_gradient (show 0 < d from Nat.zero_lt_of_lt hd) ω hx').differentiableAt.hasFDerivAt.const_smul c
    unfold gradient W
    rw [hh.fderiv,map_smul]
  have hc : H*c = ω^t := by
    unfold H c
    rw [← Real.mul_rpow (by positivity) (by positivity),show b*ω*b⁻¹ = ω by field_simp]
  have heq : H • gradient (c • W) x = x := by
    rw [hg,smul_smul,hc]
    unfold W
    rw [(model_gradient (Nat.zero_lt_of_lt hd) ω hx').gradient,hn,Real.one_rpow,mul_one,smul_smul]
    change (ω^t * (1/ω)^t) • x = x
    rw [← Real.mul_rpow hw.le (by positivity),mul_one_div,div_self hw.ne',Real.one_rpow,one_smul]
  have ha := hA x hx' y hy
  rw [hn,Real.one_rpow,Real.one_rpow,div_one,div_one] at ha
  have hbound : ‖y - gradient (c • W) x‖ ≤ C*c*(2*δ) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans ha
  have hH : 0 < H := by unfold H; positivity
  have hz := mul_le_mul_of_nonneg_left hbound hH.le
  rw [← Real.norm_of_nonneg hH.le,← norm_smul,smul_sub,heq,Real.norm_of_nonneg hH.le] at hz
  exact hz.trans_eq (by rw [← hc]; ring)
end P21481
