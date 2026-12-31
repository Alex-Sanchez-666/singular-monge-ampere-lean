import P21481.SecondSecantBound
import P21481.LinearErrorZero
import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem inverse_slope_expansions {D : Set E} {f : E → ℝ} {x p : E}
    {A B : E →L[ℝ] E} (ho : IsOpen D) (hc : ConvexOn ℝ D f)
    (hx : x ∈ D) (hf : FiniteConjugate D f)
    (ha : SlopeExpansion D f x p A)
    (hb : SlopeExpansion univ (openConjugate D f) p x B) :
    ∀ v, B (A v) = v := by
  have h : ∀ v, (B.comp A - ContinuousLinearMap.id ℝ E) v = 0 := by
    apply linear_error_zero
    intro ε hε
    let M := ‖A‖ + 1
    let δ := min 1 (ε / (‖B‖ + M))
    have hm : 0 < M := by unfold M; positivity
    have hd : 0 < δ := by unfold δ; positivity
    have he : δ * (‖B‖ + M) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    obtain ⟨r,hr,hbr⟩ := Metric.mem_nhds_iff.mp (hb δ hd)
    have h₁ : ∀ᶠ v in 𝓝 (0:E), x+v ∈ D :=
      (show Continuous (fun v => x+v) by fun_prop).continuousAt.eventually
        (ho.mem_nhds (by simpa using hx))
    filter_upwards [ha δ hd,h₁,ball_mem_nhds (0:E) (div_pos hr hm)] with v hv hD hvr
    obtain ⟨q,hq⟩ := slopes_nonempty ho hc hD
    have hq' := hv _ hq
    have hqv : ‖q-p‖ ≤ M * ‖v‖ := by
      have h' := mul_le_mul_of_nonneg_right (show δ ≤ 1 from min_le_left _ _) (norm_nonneg v)
      unfold M
      linarith [norm_sub_norm_le (q-p) (A v), A.le_opNorm v]
    have hqr : q-p ∈ ball (0:E) r := by
      rw [mem_ball,dist_zero_right] at hvr ⊢
      exact hqv.trans_lt ((mul_comm M _).trans_lt ((lt_div_iff₀ hm).mp hvr))
    have hpair := (open_conjugate_pair hf hD hq).2
    have h₂ : ‖v - B (q-p)‖ ≤ δ * ‖q-p‖ := by
      simpa using hbr hqr (x+v) (by simpa using hpair)
    have h₃ := (B.le_opNorm (q-p-A v)).trans (mul_le_mul_of_nonneg_left hq' (norm_nonneg _))
    rw [map_sub] at h₃
    change ‖B (A v) - v‖ ≤ ε * ‖v‖
    rw [norm_sub_rev]
    have h₄ := mul_le_mul_of_nonneg_left hqv hd.le
    linarith only [norm_sub_le_norm_sub_add_norm_sub v (B (q-p)) (B (A v)),h₂,h₃,h₄,
      mul_le_mul_of_nonneg_right he (norm_nonneg v)]
  exact fun v => sub_eq_zero.mp (h v)

end P21481
