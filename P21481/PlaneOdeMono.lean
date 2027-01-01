import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
open Filter Topology Set
namespace P21481

theorem plane_ode_mono {f : ℝ → ℝ}
    (h : ∀ᶠ t in atTop, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) :
    ∃ b, MonotoneOn f (Ici b) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  refine ⟨b,monotoneOn_of_deriv_nonneg (convex_Ici b) ?_ ?_ ?_⟩
  · intro x hx
    exact (hb x hx).choose_spec.1.continuousAt.continuousWithinAt
  · intro x hx
    exact (hb x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨d,hd,hp⟩ := hb x (interior_subset hx)
  rwa [hd.deriv]

theorem plane_ode_limit {f : ℝ → ℝ}
    (h : ∃ b, MonotoneOn f (Ici b)) {C : ℝ} (hu : ∀ᶠ t in atTop, f t ≤ C) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨r,hr⟩ := eventually_atTop.1 hu
  let g := fun x => f (max (max b r) x)
  have hm : Monotone g := by
    intro x y hxy
    exact hb (le_trans (le_max_left b r) (le_max_left _ x))
      (le_trans (le_max_left b r) (le_max_left _ y)) (max_le_max le_rfl hxy)
  have hC : BddAbove (range g) := by
    refine ⟨C,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hr _ ((le_max_right b r).trans (le_max_left _ x))
  refine ⟨_,(tendsto_atTop_ciSup hm hC).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (max b r)] with x hx
  exact congrArg f (max_eq_right hx)
end P21481
