import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace P21481

theorem negative_power_curvature {γ u p q : ℝ} (hg : 0 ≤ γ) (hu : 0 < u)
    (h : (1+γ)*p^2 ≤ u*q) :
    q * (-γ) * u^(-γ-1) + p * (-γ) * (p * (-γ-1) * u^(-γ-1-1)) ≤ 0 := by
  have he : u^(-γ-1) = u^(-γ-1-1)*u := by
    rw [← Real.rpow_add_one hu.ne',sub_add_cancel]
  rw [he]
  have hh := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ γ * u^(-γ-1-1) by positivity) (sub_nonpos.mpr h)
  linarith only [hh]

theorem negative_power_concave {S : Set ℝ} {g p q : ℝ → ℝ} {γ : ℝ}
    (hg : 0 ≤ γ) (hs : Convex ℝ S) (hp : ∀ t ∈ S, 0 < g t)
    (h1 : ∀ t ∈ S, HasDerivAt g (p t) t)
    (h2 : ∀ t ∈ S, HasDerivAt p (q t) t)
    (h : ∀ t ∈ S, (1+γ)*(p t)^2 ≤ g t*q t) :
    ConcaveOn ℝ S (fun t => g t ^ (-γ)) := by
  let d := fun t => p t * (-γ) * g t ^ (-γ-1)
  have hd (t : ℝ) (ht : t ∈ S) : HasDerivAt (fun s => g s ^ (-γ)) (d t) t :=
    (h1 t ht).rpow_const (.inl (hp t ht).ne')
  refine concaveOn_of_hasDerivWithinAt2_nonpos hs
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (f'' := fun t => q t*(-γ)*g t^(-γ-1)+p t*(-γ)*(p t*(-γ-1)*g t^(-γ-1-1))) ?_ ?_
  · intro t ht
    have ht' := interior_subset ht
    exact (((h2 t ht').mul_const (-γ)).mul
      ((h1 t ht').rpow_const (p:=-γ-1) (.inl (hp t ht').ne'))).hasDerivWithinAt
  exact fun t ht => negative_power_curvature hg (hp t (interior_subset ht)) (h t (interior_subset ht))
end P21481
