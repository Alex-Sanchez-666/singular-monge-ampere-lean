import P21481.InteriorUnique
import P21481.SingletonPoint
import P21481.MedianRates
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem continuous_interior_ranks (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    : ContinuousOn (gradient (dualBall u)) X ∧
      ∀ y ∈ X, gradient (dualBall u) y ∈ ball (0:E) 1 ∧
        slopes univ (dualBall u) y = {gradient (dualBall u) y} := by
  have hs := fun y (hy : y ∈ X) => unique_interior_rank hc hlaw ho hX hfull hb hy
  refine ⟨continuous_gradient_singletons isOpen_univ (dual_convex hc) (subset_univ X)
    (fun y hy => (hs y hy).imp fun _ h => h.2),?_⟩
  intro y hy
  obtain ⟨x,hx,he⟩ := hs y hy
  rw [(singleton_at_point isOpen_univ (dual_convex hc) (mem_univ y) he).2.1]
  exact ⟨hx,he⟩

/-- The full-support clause of th:unique. The only additional literature
input is differentiability off zero from Figalli, Theorem 1.1. -/
theorem full_support_homeomorphism {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (he : Module.finrank ℝ E = d) (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (figalli : ∀ x ∈ ball (0:E) 1, x ≠ 0 → DifferentiableAt ℝ u x) :
    MedianScale u d ∧ ∃ H : (ball (0:E) 1) ≃ₜ E,
      (∀ x, H x = gradient u x) ∧ (∀ y, (H.symm y : E) = gradient (dualBall u) y) := by
  have hf : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ (univ : Set E) :=
    Eventually.of_forall fun _ => trivial
  have hb' : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ univ ∩ ball 0 M → c ≤ p y ∧ p y ≤ C := by simpa using hb
  obtain ⟨_,hr,_,h0,_⟩ := median_scale_convex_support hd he hc hlaw convex_univ hf hb'
  obtain ⟨hF,hdual⟩ := continuous_interior_ranks hc hlaw isOpen_univ convex_univ hf hb'
  have hQ (x : E) (hx : x ∈ ball (0:E) 1) :
      slopes (ball 0 1) u x = {gradient u x} := by
    by_cases h : x = 0
    · exact h.symm ▸ h0
    have hd' := figalli x hx h
    ext p
    rw [mem_singleton_iff]
    exact ⟨fun hp => (gradient_eq_slope isOpen_ball hx hd' hp).symm,
      fun hp => hp.symm ▸ gradient_slope isOpen_ball hc hx hd'⟩
  have hcont := continuous_gradient_singletons isOpen_ball hc (Subset.refl _)
    (fun x hx => ⟨_,hQ x hx⟩)
  let H : (ball (0:E) 1) ≃ₜ E := {
    toFun := fun x => gradient u x
    invFun := fun y => ⟨gradient (dualBall u) y,(hdual y trivial).1⟩
    left_inv := by
      intro x
      apply Subtype.ext
      have h := (dual_pair_iff (y:=gradient u x) hc x.property).mpr (by simp [hQ x x.property])
      rw [(hdual _ trivial).2,mem_singleton_iff] at h
      exact h.symm
    right_inv := by
      intro y
      have h := (dual_pair_iff (y:=y) hc (hdual y trivial).1).mp (by simp [(hdual y trivial).2])
      rw [hQ _ (hdual y trivial).1,mem_singleton_iff] at h
      exact h.symm
    continuous_toFun := continuousOn_iff_continuous_domRestrict.mp hcont
    continuous_invFun := (continuousOn_univ.mp hF).subtype_mk _ }
  exact ⟨hr,H,fun _ => rfl,fun _ => rfl⟩
end P21481
