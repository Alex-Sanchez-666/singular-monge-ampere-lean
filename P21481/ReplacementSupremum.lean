import P21481.ReplacementLemma
import P21481.UnitBallHessianBounds
import P21481.ScaledSupSum
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem replacement_supremum (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E) (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ δ > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ m > (0:ℝ), ∃ B > (0:ℝ), ∃ M > (0:ℝ),
    ∀ x : E, ∀ r > (0:ℝ), (∀ y ∈ ball x r, ‖y‖ ∈ Ioo (1/2:ℝ) 2) →
    ∀ (U : E → ℝ) (g : E) (k ε : ℝ), ConvexOn ℝ (ball x r) U →
    0 ≤ ε →
    let errors := (fun y => |removePlane U g k y - W y|) '' ball x r
    let η := sSup errors
    BddAbove errors → η/r^2 + ε ≤ δ →
    (∀ D ⊆ ball x r, MeasurableSet D →
      ENNReal.ofReal (1-ε) * μ (slopeImage (ball x r) W D) ≤ μ (slopeImage (ball x r) U D) ∧
      μ (slopeImage (ball x r) U D) ≤ ENNReal.ofReal (1+ε) * μ (slopeImage (ball x r) W D)) →
    ∃ V : E → ℝ,
      let D := ball x (c*r)
      let H := fderiv ℝ (gradient (fun w => V (x + r • w) / r^2))
      D ⊆ ball x r ∧ ConvexOn ℝ D V ∧
      (∀ y ∈ D, ContDiffAt ℝ 2 V y ∧
        (fderiv ℝ (gradient V) y).det = (fderiv ℝ (gradient W) y).det) ∧
      sSup ((fun y => |removePlane U g k y - V y|) '' D) ≤ C*ε*r^2 ∧
      sSup ((fun y => |(V-W) y|) '' D) + r*sSup ((fun y => ‖gradient (V-W) y‖) '' D) +
        r^2*sSup ((fun y => ‖fderiv ℝ (gradient (V-W)) y‖) '' D) ≤ C*(η+ε*r^2) ∧
      ∀ y ∈ ball (0:E) c, (∀ v, m*‖v‖^2 ≤ ⟪H y v,v⟫ ∧ ⟪H y v,v⟫ ≤ B*‖v‖^2) ∧
        ∀ z ∈ ball (0:E) c, ‖H y - H z‖ ≤ M*Real.sqrt ‖y-z‖ := by
  intro W
  obtain ⟨δ,hδ,c,hc,C,hC,m,hm,B,hB,M,hM,h⟩ := replacement_lemma μ dir cmp reg sch hd
  refine ⟨δ,hδ,c,hc,3*C,by positivity,m,hm,B,hB,M,hM,?_⟩
  intro x r hr hr' U g k ε hu he errors η hb hsmall hma
  have herr (y : E) (hy : y ∈ ball x r) : |removePlane U g k y - W y| ≤ η :=
    le_csSup hb ⟨y,hy,rfl⟩
  have hn := (abs_nonneg _).trans (herr x (mem_ball_self hr))
  obtain ⟨V,hi,hv,hh⟩ := h x r hr hr' U g k ε η hu he hn hsmall herr hma
  have hne : (ball x (c*r)).Nonempty := ⟨x,mem_ball_self (by positivity)⟩
  refine ⟨V,hi,hv,fun y hy => ⟨(hh y hy).2.2.1,(hh y hy).2.2.2.1⟩,?_,?_,?_⟩
  · apply csSup_le (hne.image _)
    rintro _ ⟨y,hy,rfl⟩
    exact (hh y hy).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ 3*C) he) (sq_nonneg r))
  · rw [mul_assoc (3:ℝ) C]
    exact scaled_sup_sum hne hr (fun y hy => (hh y hy).2.1)
  exact unit_ball_hessian_bounds (V := V) hr
    (fun y hy => ⟨(hh y hy).2.2.1,(hh y hy).2.2.2.2⟩)

end P21481
