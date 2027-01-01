import P21481.PlaneGreenStrip
import P21481.PlaneCloseStrip
import P21481.PlaneSideLimit
import P21481.PlaneFluxIntegrable
import P21481.PlaneFluxLimits
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeTrace_local {c C b : ℝ} (hc : 0 < c) (hC : 0 ≤ C) {H : ℝ → ℝ → ℝ}
    (hd : ∀ p, Differentiable ℝ (H p)) (hb : PlaneHeightGrowth c C H) :
    ∃ A ≥ (0:ℝ), ∀ y > 0, y ≤ b → ∀ p, planeTrace (planeAverage H) p y ≤ A*(1+|p|) := by
  let M := Real.sqrt (4*c*b)
  have hm : 0 ≤ M := Real.sqrt_nonneg _
  refine ⟨2*C*(1+M),by positivity,?_⟩
  intro y hy h p
  have hs : Real.sqrt (4*c*y) ≤ M :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by positivity))
  have hh : Real.sqrt (1+|p|+Real.sqrt (4*c*y)) ≤ (1+M)*(1+|p|) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have ha : 1+|p|+Real.sqrt (4*c*y) ≤ (1+M)*(1+|p|) := by
      nlinarith [mul_nonneg hm (abs_nonneg p)]
    exact ha.trans (le_self_pow₀ (by nlinarith [abs_nonneg p,mul_nonneg hm (abs_nonneg p)]) (by decide))
  rw [mul_assoc]
  exact (planeAverage_bound hc hC hd hb hy p).trans (mul_le_mul_of_nonneg_left hh (by positivity))

/-- Green cancellation under the vertical equation, growth and integrability inputs. -/
theorem plane_green_of_equation {c P C : ℝ} (hc : 0 < c) (hp : 1 < P) (hC : 0 ≤ C)
    {H Q : ℝ → ℝ → ℝ} (hd : ∀ p, Differentiable ℝ (H p))
    (hz : ∀ p, ContinuousAt (deriv (H p)) 0)
    (hm : ∀ y, StronglyMeasurable (fun p => H p y))
    (hn : ∀ y, StronglyMeasurable (fun p => deriv (H p) y))
    (hb : PlaneHeightGrowth c C H)
    (he : PlaneEquation c (planeAverage H) Q)
    (hq : ∀ a > 0, ∀ b ≥ a, ∃ D : ℝ, ∀ y ∈ Icc a b, ∀ p, |Q y p| ≤ D*(1+|p|)^2)
    (hi : ∀ a > 0, ∀ b ≥ a, ∀ R ≥ (0:ℝ), PlaneBoxIntegrable c P (planeAverage H) Q a b (-R) R)
    (hs : Integrable (Function.uncurry (planeSource c P (planeAverage H) Q))
      ((volume.restrict (Ioi 0)).prod volume)) :
    (∫ y in Ioi 0, ∫ p, planeSource c P (planeAverage H) Q y p) = 0 := by
  obtain ⟨h0,htop⟩ := planeFlux_limits hc hp hC hd hz hm hn hb
  refine plane_close_strip hc hs.integral_prod_left h0 htop ?_
  intro a ha b hab
  have hf (t : ℝ) (ht : 0 < t) : Integrable (fun p => planeFlux c P (planeAverage H) p t) := by
    obtain ⟨A,_,hA⟩ := planeTrace_local (b:=t) hc hC hd hb
    obtain ⟨h1,h2⟩ := planeAverage_measurable hd hm hn t
    exact planeFlux_integrable hc hp ht h1 h2 (hA t ht le_rfl)
  refine plane_green_strip hc hp ha hab he (hi a ha b hab) (hs.mono_measure
    (Measure.prod_mono (Measure.restrict_mono (fun _ hy => ha.trans_le hy.1) le_rfl) le_rfl)) hf ?_
  obtain ⟨A,hA,ht⟩ := planeTrace_local (b:=b) hc hC hd hb
  obtain ⟨D,hD⟩ := hq a ha b hab
  refine planeSide_limit (D:=max A D) hc hp ha ?_ ?_
  · intro y hy p
    have h := ht y (ha.trans_le hy.1) hy.2 p
    exact ((le_add_of_nonneg_left (abs_nonneg _)).trans h).trans
      (mul_le_mul (le_max_left _ _) (by nlinarith [abs_nonneg p,sq_nonneg |p|]) (by positivity)
        (hA.trans (le_max_left _ _)))
  intro y hy p
  exact (hD y hy p).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end
end P21481
