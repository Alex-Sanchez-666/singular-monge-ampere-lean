import P21481.PlaneShell
open Set
namespace P21481

def planeWindowBand (P t : ℝ) : Set ℝ :=
  {p | |p| ≤ t*P ∧ t*P ≤ 2*(P+|p|)}

theorem plane_window_cover {P : ℝ} (hp : 0 < P) :
    (⋃ n : ℕ, planeWindowBand P (2^n)) = univ := by
  classical
  apply eq_univ_of_forall
  intro p
  have h : ∃ n : ℕ, |p| ≤ (2:ℝ)^n*P := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (|p|/P) (by norm_num : (1:ℝ) < 2)
    exact ⟨n,((div_lt_iff₀ hp).mp hn).le⟩
  let n := Nat.find h
  refine mem_iUnion.mpr ⟨n,Nat.find_spec h,?_⟩
  by_cases hn : n = 0
  · rw [hn,pow_zero]
    linarith [abs_nonneg p]
  have hl := lt_of_not_ge (Nat.find_min h (show n-1 < n by omega))
  rw [show (2:ℝ)^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
  linarith
end P21481
