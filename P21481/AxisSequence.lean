import P21481.SectionSpectrum
open Set Filter Topology
namespace P21481
variable {d : ℕ} [NeZero d]

theorem axis_subsequence (l : ℕ → Fin d → ℝ) (hp : ∀ n i, 0 < l n i)
    (hm : ∀ n, Antitone (l n)) :
    ∃ (φ : ℕ → ℕ) (r : Fin d → ℝ), StrictMono φ ∧ r 0 = 1 ∧ Antitone r ∧
      (∀ i, 0 ≤ r i) ∧ ∀ i, Tendsto (fun n => l (φ n) i / l (φ n) 0) atTop (𝓝 (r i)) := by
  let q := fun n i => l n i / l n 0
  have hq : ∀ n, q n ∈ Icc (0:Fin d → ℝ) 1 := by
    intro n
    exact ⟨fun i => (div_pos (hp n i) (hp n 0)).le,
      fun i => (div_le_one (hp n 0)).mpr (hm n (Fin.zero_le i))⟩
  obtain ⟨r,hr,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hq
  have H (i : Fin d) : Tendsto (fun n => l (φ n) i / l (φ n) 0) atTop (𝓝 (r i)) :=
    tendsto_pi_nhds.mp ht i
  refine ⟨φ,r,hφ,?_,?_,hr.1,H⟩
  · exact tendsto_nhds_unique (H 0) (by
      simp only [div_self (hp _ _).ne']
      exact tendsto_const_nhds)
  intro i j hij
  exact le_of_tendsto_of_tendsto (H j) (H i) (Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (hm _ hij) (hp _ _).le)
end P21481
