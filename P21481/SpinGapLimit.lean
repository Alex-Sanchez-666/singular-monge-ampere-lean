import P21481.SpinGap
import P21481.SecondQuotientPath
import P21481.TurnQuadraticSum
import P21481.PlaneSpin
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ E)

theorem spinGap_limit {f : E → ℝ} {x p : E} {A : E →L[ℝ] E}
    (ha : SecondExpansion f x p A) (hp : ⟪p,x⟫ = f x) (hx : ‖x‖ = 1)
    (hz : A x = 0) :
    Tendsto (fun t => spinGap b f t x) (𝓝[>] 0)
      (𝓝 (LinearMap.trace ℝ E A.toLinearMap)) := by
  have hh (i j : Fin k) :
      Tendsto (fun t => (f (planeSpin b i j t x) - f x -
        ⟪p,planeSpin b i j t x - x⟫) / t^2 / 4) (𝓝[>] 0)
        (𝓝 (⟪A (planeTurn b i j x),planeTurn b i j x⟫ / 2)) := by
    let u := fun t : ℝ => (2:ℝ) • planeTurn b i j x +
      t • (x - (2:ℝ) • planePart b i j x)
    have hu : Tendsto u (𝓝[>] 0) (𝓝 ((2:ℝ) • planeTurn b i j x)) := by
      have hc : Continuous u := by unfold u; fun_prop
      simpa [u] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    have he (t : ℝ) : planeSpin b i j t x = x + t • u t := by
      rw [planeSpin_apply]
      unfold u
      module
    have ht := (second_quotient_path ha u hu).div_const 4
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,
      show ∀ a : ℝ, 2 * (2*a) / 2 / 4 = a / 2 from fun a => by ring] at ht
    simp_rw [he,add_sub_cancel_left]
    exact ht
  simp_rw [spinGap_sum b f _ x p hp]
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hh i j

  have he := turn_quadratic_sum b A.toLinearMap x hx hz
  change (∑ i, ∑ j, ⟪A (⟪b i,x⟫ • b j - ⟪b j,x⟫ • b i),⟪b i,x⟫ • b j - ⟪b j,x⟫ • b i⟫) =
    2 * LinearMap.trace ℝ E A.toLinearMap at he
  have heq : (∑ i, ∑ j, ⟪A (planeTurn b i j x),planeTurn b i j x⟫ / 2) =
      LinearMap.trace ℝ E A.toLinearMap := by
    simp_rw [← Finset.sum_div,planeTurn_apply]
    rw [he,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [heq] at h
  exact h

end P21481
