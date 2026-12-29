import P21481.AngularPower
import P21481.AngularTwoTerms
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

theorem angularPotential_strict (e : E) (ha : 0 < a) (hl : a < l)
    (hp : ∀ w ∈ W, 0 < f w) (hc : ConcaveOn ℝ W (inverseRoot a f)) :
    StrictConvexOn ℝ (sectionCone e W) (angularPotential e l a f) := by
  unfold angularPotential
  simpa only [one_mul,pow_one] using
    angular_power_strict (r:=1) (m:=l) e ha (by omega) hp hc

theorem angularRank_strict (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (ha : 0 < a) (hl : a+1 < l)
    (hp : ∀ w ∈ W, 0 < f w) (hc : ConcaveOn ℝ W (inverseRoot a f))
    (hg : ∀ w ∈ W, 0 < angularSize a f D w)
    (hk : ConcaveOn ℝ W (inverseRoot (a+1) (angularSize a f D))) :
    StrictConvexOn ℝ (sectionCone e W) (fun y => ‖angularRank e l a f D y‖^2) := by
  have h1 := angular_power_strict (r:=2) (m:=2*l) e (Nat.succ_pos a) (by omega) hg hk
  have h2 := angular_power_strict (r:=2) (m:=2*l-1) e ha (by omega) hp hc
  have h3 : 0 < (l:ℝ)-a := sub_pos.mpr (by exact_mod_cast (show a < l by omega))
  have h4 : 0 < 4*(l:ℝ)*((l:ℝ)-a) := by
    have : 0 < l := by omega
    positivity
  refine ⟨h1.1,?_⟩
  intro u hu v hv hn s t hs ht hst
  have hz := h1.1 hu hv hs.le ht.le hst
  have h := h1.2 hu hv hn hs ht hst
  have g := h2.2 hu hv hn hs ht hst
  simp only [smul_eq_mul] at h g ⊢
  have hl' : 0 < l := by omega
  rw [angularRank_two_terms hl' a f D he ho hz.1,angularRank_two_terms hl' a f D he ho hu.1,
    angularRank_two_terms hl' a f D he ho hv.1]
  linarith only [h,mul_lt_mul_of_pos_left g h4]
end P21481
