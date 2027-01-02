import P21481.SectionPointElliptic
import P21481.SectionHessianUpper
import P21481.SectionUniformDepth
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


def FrozenOscillation (a b r B : ℝ) : Prop :=
  ∀ (D : Set E) (u : E → ℝ) (k : ℝ), a ≤ k → k ≤ b →
    ball (0:E) r ⊆ D → D ⊆ ball 0 (2*(Module.finrank ℝ E:ℝ)+1) →
    FrozenSectionModel μ D u k →
    ∀ q : ℝ, 0 < q → q ≤ r/2 → SectionHessianControl u B q

theorem section_ellipticity_of_oscillation {B : ℝ}
    (ha : 0 < a) (b : ℝ) (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ κ > (0:ℝ), FrozenOscillation μ a b r B → FrozenHessianBounds μ a b r B κ := by
  obtain ⟨M,hM,hdepth⟩ := section_uniform_depth μ
    (show 0 < 2*(Module.finrank ℝ E:ℝ)+1 by positivity) b
  let q := r/2
  have hq : 0 < q := half_pos hr
  let K := (2*M + 2*B*q^3)/q^2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨a / K^(Module.finrank ℝ E - 1),by positivity,?_⟩
  intro hosc D u k hak hkb hi ho hu
  have h := hosc D u k hak hkb hi ho hu
  have hc := h q hq le_rfl
  have hd := hdepth 0 D u (fun _ => k) hu.1 ho hu.2.1 (fun _ _ => hkb)
    (by rw [hu.2.2.2 D Subset.rfl hu.1.measurableSet,setLIntegral_const])
  have hsub : closedBall (0:E) q ⊆ D := (closedBall_subset_ball (half_lt_self hr)).trans hi
  have hb : ‖fderiv ℝ (gradient u) 0‖ ≤ K :=
    section_hessian_upper hq hB hM hc (fun y hy => hd y (hsub hy))
  have he := section_point_elliptic μ hu (hi (mem_ball_self hr))
    (hc.1 0 (mem_closedBall_self hq.le)) ha hak hK hb
  exact ⟨h,fun y => (he.2.2 y).1⟩
end P21481
