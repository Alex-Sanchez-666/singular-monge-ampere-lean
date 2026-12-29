import P21481.SectionSpectrum
open Set Filter Topology
namespace P21481
variable {d : ℕ} [NeZero d]

theorem split_limiting_axes (r : Fin d → ℝ) (h0 : r 0 = 1) (hm : Antitone r)
    (hp : ∀ i, 0 ≤ r i) (hz : ∃ j, r j = 0) :
    ∃ k : ℕ, 0 < k ∧ k < d ∧ (∀ i : Fin d, i.val < k → 0 < r i) ∧
      ∀ i : Fin d, k ≤ i.val → r i = 0 := by
  classical
  let S := Finset.univ.filter fun i => r i = 0
  obtain ⟨j,hj⟩ := hz
  have hs : S.Nonempty := ⟨j,by simp [S,hj]⟩
  let a := S.min' hs
  have ha : r a = 0 := (Finset.mem_filter.mp (S.min'_mem hs)).2
  refine ⟨a.val,?_,a.isLt,?_,?_⟩
  · by_contra! h
    have he : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    simp [he,h0] at ha
  · intro i hi
    exact lt_of_le_of_ne (hp i) (fun he =>
      (not_le.mpr (show i < a from hi)) (S.min'_le i (by simp [S,he.symm])))
  intro i hi
  exact le_antisymm ((hm (show a ≤ i from hi)).trans ha.le) (hp i)
end P21481
