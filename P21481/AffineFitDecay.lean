import P21481.ImproveAffineFit
import P21481.FlatnessDecay
import P21481.ReplacementLemma
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem affine_fit_decay {x g : E} {U W V : E → ℝ} {k s q M C ε : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hq : 0 < q) (hq' : q ≤ 1/2)
    (hm : 1 ≤ M) (hc : 0 < C) (h1 : C*q ≤ 1/4) (h2 : 2*C ≤ M*q^3) (he : 0 ≤ ε)
    (hg : ‖g‖ ≤ 4*C*M*ε*(1-s))
    (h : ∀ y ∈ ball x (q^2*s^2), |removePlane U g k y - V y| ≤ C*ε*(s^2)^2 ∧
      ContDiffAt ℝ 2 (V-W) y ∧
      |(V-W) y| + s^2*‖gradient (V-W) y‖ + (s^2)^2*‖fderiv ℝ (gradient (V-W)) y‖ ≤
        C*(M*ε*s^3 + ε*(s^2)^2)) :
    ∃ (g' : E) (k' : ℝ), ‖g'‖ ≤ 4*C*M*ε*(1-q*s) ∧
      ∀ y ∈ ball x ((q*s)^2), |removePlane U g' k' y - W y| ≤ M*ε*(q*s)^3 := by
  obtain ⟨g',k',hg',hh⟩ := improve_affine_fit (by positivity : 0 < s^2) hq (by positivity) h
  obtain ⟨hv,hd⟩ := flatness_decay hs hs' hq hq' hm hc h1 h2 he
  refine ⟨g',k',by linarith,?_⟩
  rw [mul_pow q s]
  exact fun y hy => (hh y hy).trans hv

end P21481
