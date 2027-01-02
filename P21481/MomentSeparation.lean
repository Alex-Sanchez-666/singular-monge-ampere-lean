import P21481.LowerMomentInverse
open Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => C(sphere (0:E) 1,ℝ)

/-- A least nonzero moment can be corrected to a genuine eigenfunctional.
The two parities never interact, including in dimension one. -/
theorem separation_of_moments
    (h : ∀ F : X, F ≠ 0 →
      ∃ (M : ℕ → X →L[ℝ] ℝ) (a : ℕ → ℝ), (∃ n, M n F ≠ 0) ∧
        (∀ n < 2, a n = 0) ∧ ∀ n U V, AngularLaplacianPair U V →
          M n V = modeValue (Module.finrank ℝ E) n * M n U + a n * M (n-2) U) :
    SphericalHarmonicSeparation E := by
  classical
  intro F hF
  obtain ⟨M,a,hm,hz,hr⟩ := h F hF
  let n := Nat.find hm
  have hn : M n F ≠ 0 := Nat.find_spec hm
  by_cases h2 : 2 ≤ n
  · have : Nontrivial E := by
      by_contra ht
      have : Subsingleton E := not_nontrivial_iff_subsingleton.mp ht
      apply hF
      ext x
      have hx : dist (x:E) 0 = 1 := x.property
      rw [Subsingleton.elim (x:E) 0,dist_self] at hx
      exact (zero_ne_one hx).elim
    have hd := Module.finrank_pos (R:=ℝ) (M:=E)
    obtain ⟨L,hL,he⟩ := lower_moment_inverse hd M a hz hr F _ _ (mode_gap hd h2)
      (fun k hk => not_not.mp (Nat.find_min hm (show k < n by omega)))
    refine ⟨n,M n - a n • L,by simp [hL,hn],?_⟩
    intro U V hp
    simp only [sub_apply,smul_apply,smul_eq_mul,
      hr n U V hp,he U V hp,modeValue]
    ring
  refine ⟨n,M n,hn,?_⟩
  intro U V hp
  rw [hr n U V hp,hz n (by omega),zero_mul,add_zero,modeValue]
end P21481
