import P21481.HeightWindowBounds
open Filter Topology Set
namespace P21481

theorem window_step_exists (N : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ a > (0:ℝ), (1+a)^N ≤ 1+q := by
  have h : Continuous (fun a : ℝ => (1+a)^N) := by fun_prop
  have he := (h.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
    (gt_mem_nhds (show (1+(0:ℝ))^N < 1+q by simpa using hq))
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,he⟩ := (ha.and he).exists
  exact ⟨a,ha,he.le⟩

theorem midpoint_index (m : ℕ) (n : ℤ) (hn : n.natAbs ≤ m) :
    ∃ j : ℕ, j ≤ m+m ∧ (2:ℝ)^m * 2^n = 2^j := by
  refine ⟨((m:ℤ)+n).toNat,by omega,?_⟩
  rw [← zpow_natCast (2:ℝ) m, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    ← zpow_natCast (2:ℝ) ((m:ℤ)+n).toNat,Int.toNat_of_nonneg (by omega)]

end P21481
