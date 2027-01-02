import P21481.AngularLaplacianPair
open Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => C(sphere (0:E) 1,ℝ)

noncomputable def modeValue (d n : ℕ) : ℝ := -((n:ℝ)*(n+(d:ℝ)-2))

theorem mode_gap {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    modeValue d n < modeValue d (n-2) := by
  unfold modeValue
  rw [Nat.cast_sub hn,Nat.cast_ofNat]
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h' : (0:ℝ) < d := by exact_mod_cast hd
  nlinarith

/-- Solve the triangular system below a fixed degree. The correction
vanishes on any function whose moments vanish through degree n. -/
theorem lower_moment_inverse (hd : 0 < Module.finrank ℝ E)
    (M : ℕ → X →L[ℝ] ℝ) (a : ℕ → ℝ) (hz : ∀ n < 2, a n = 0)
    (hr : ∀ n U V, AngularLaplacianPair U V →
      M n V = modeValue (Module.finrank ℝ E) n * M n U + a n * M (n-2) U)
    (F : X) (z : ℝ) (n : ℕ) (hs : z < modeValue (Module.finrank ℝ E) n)
    (hf : ∀ k ≤ n, M k F = 0) :
    ∃ L : X →L[ℝ] ℝ, L F = 0 ∧ ∀ U V, AngularLaplacianPair U V →
      L V = z * L U + M n U := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let c := modeValue (Module.finrank ℝ E) n
    have hc : c-z ≠ 0 := (sub_pos.mpr hs).ne'
    have aux : ∃ K : X →L[ℝ] ℝ, K F = 0 ∧ ∀ U V, AngularLaplacianPair U V →
        K V = z * K U + a n * M (n-2) U := by
      by_cases hn : 2 ≤ n
      · obtain ⟨K,hK,he⟩ := ih (n-2) (by omega) (hs.trans (mode_gap hd hn))
          (fun k hk => hf k (by omega))
        refine ⟨a n • K, by simp [hK], ?_⟩
        intro U V h
        simp only [smul_apply,smul_eq_mul,he U V h]
        ring
      exact ⟨0, rfl, fun U V _ => by simp [hz n (by omega)]⟩
    obtain ⟨K,hK,he⟩ := aux
    refine ⟨(c-z)⁻¹ • (M n - K), by simp [hK,hf n le_rfl], ?_⟩
    intro U V h
    simp only [smul_apply,sub_apply,smul_eq_mul,
      hr n U V h,he U V h]
    change (c-z)⁻¹ * (c * M n U + _ - _) = _
    field_simp
    ring
end P21481
