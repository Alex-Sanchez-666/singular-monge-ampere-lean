import P21481.SectionRelativeConvergence
open Filter Topology
namespace P21481

theorem section_relative_tail {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {u : ℕ → F} {e : ℕ → ℝ} {N : ℕ} (hs : Summable e)
    (hd : ∀ i, N ≤ i → ‖u i - u (i+1)‖ ≤ e i * ‖u i‖) :
    ∃ P : F, Tendsto u atTop (𝓝 P) ∧ ∀ n,
      dist (u (n+N)) P ≤ ∑' j, |e (n+j+N)| *
        (Real.exp (∑' i, |e (i+N)|) * ‖u N‖) := by
  have h (i : ℕ) : ‖u (i+N) - u (i+1+N)‖ ≤ e (i+N) * ‖u (i+N)‖ := by
    rw [show i+1+N = i+N+1 by omega]
    exact hd _ (by omega)
  obtain ⟨P,hP,hbound⟩ := section_relative_convergence (u:=fun i => u (i+N))
    ((summable_nat_add_iff N).mpr hs) h
  exact ⟨P,(tendsto_add_atTop_iff_nat N).mp hP,by simpa only [zero_add] using hbound⟩
end P21481
