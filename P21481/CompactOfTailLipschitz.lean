import P21481.ErrorAscoli
import P21481.ModelRadial
open Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem compact_of_tail_lipschitz (F : ℕ → E → ℝ) (L : ℝ) {κ : ℝ} (hk : 0 < κ)
    (hb : ∀ i x, |F i x| ≤ ‖x‖^κ)
    (hl : ∀ᶠ i in atTop, ∀ x : E, x ≠ 0 → ∀ y ∈ ball x ‖x‖,
      |F i y - F i x| ≤ (2*‖x‖)^(κ-1) * ‖y-x‖ * L) :
    ∃ (Z : E → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (F ∘ φ) Z atTop {x : E | x ≠ 0} := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hl
  let G := fun i : ℕ => F (N+i)
  have he : Equicontinuous G := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    by_cases hx : x = 0
    · subst x
      have ht : Continuous (fun y : E => ‖y‖^κ) := continuous_norm.rpow_const (fun _ => Or.inr hk.le)
      have hz : ‖(0:E)‖^κ < ε := by rwa [norm_zero,Real.zero_rpow hk.ne']
      filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hz)] with y hy
      intro i
      have h0 : G i 0 = 0 := by
        have hh := hb (N+i) 0
        rw [norm_zero,Real.zero_rpow hk.ne'] at hh
        exact abs_nonpos_iff.mp hh
      rw [dist_comm,Real.dist_eq,h0,sub_zero]
      exact (hb _ _).trans_lt hy
    have ht : Continuous (fun y : E => (2*‖x‖)^(κ-1) * ‖y-x‖ * L) := by fun_prop
    have hz : (2*‖x‖)^(κ-1) * ‖x-x‖ * L < ε := by simpa using hε
    filter_upwards [ball_mem_nhds x (norm_pos_iff.mpr hx),
      ht.continuousAt.eventually (gt_mem_nhds hz)] with y hy h
    intro i
    rw [dist_comm,Real.dist_eq]
    exact (hN (N+i) (by omega) x hx y hy).trans_lt h
  obtain ⟨Z,φ,hφ,h⟩ := error_ascoli G he (fun i => hb (N+i))
  exact ⟨Z,fun i => N+φ i,fun _ _ hij => Nat.add_lt_add_left (hφ hij) N,h⟩

end P21481
