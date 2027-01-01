import P21481.GeometricWindowLimit
import P21481.ProjectionLimitRange
import P21481.LongPlaneRank
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


theorem plane_limit_of_rotation (V : ℝ → Submodule ℝ E) (ρ : ℝ → ℝ) (k : ℕ)
    {t H D η : ℝ} (ht : 0 < t) (hh : 1 < H) (hd : 0 < D) (he : 0 < η)
    (hr : ∀ s ≥ t, Module.finrank ℝ (V s) = k) (h : ρ t ≤ η)
    (step : ∀ s ≥ t, ρ s ≤ η → ρ (H*s) ≤ ρ s / 2)
    (rot : ∀ s ≥ t, ρ s ≤ η → ∀ r ∈ Icc s (H*s),
      dist (V s).starProjection (V r).starProjection ≤ D * ρ s) :
    ∃ W : Submodule ℝ E, Module.finrank ℝ W = k ∧
      Tendsto (fun s => (V s).starProjection) atTop (𝓝 W.starProjection) := by
  have ht' (n : ℕ) : t ≤ H^n*t :=
    le_mul_of_one_le_left ht.le (one_le_pow₀ hh.le)
  have hη (n : ℕ) : (1/2:ℝ)^n * η ≤ η :=
    mul_le_of_le_one_left he.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hi (n : ℕ) : ρ (H^n*t) ≤ (1/2:ℝ)^n * η := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hx := step _ (ht' n) (ih.trans (hη n))
      rw [pow_succ' H,mul_assoc,pow_succ' (1/2:ℝ)]
      linarith
  have hu (n : ℕ) (s) (hs : s ∈ Icc (H^n*t) (H^(n+1)*t)) :
      dist (V (H^n*t)).starProjection (V s).starProjection ≤ D*η*(1/2:ℝ)^n := by
    rw [pow_succ',mul_assoc] at hs
    refine (rot _ (ht' n) ((hi n).trans (hη n)) s hs).trans ?_
    rw [mul_right_comm D,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hi n) hd.le
  obtain ⟨P,hp⟩ := geometric_window_limit (fun s => (V s).starProjection)
    hh ht (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hu
  let W := LinearMap.range P.toLinearMap
  have heq : P = W.starProjection := projection_limit_range (V:=fun n => V (n:ℝ))
    (hp.comp tendsto_natCast_atTop_atTop)
  rw [heq] at hp
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop t).and (Metric.tendsto_nhds.mp hp 1 one_pos)).exists
  refine ⟨W,?_,hp⟩
  rw [← hr s hs]
  exact le_antisymm (nearby_plane_rank_le _ _ (by rw [dist_comm]; exact hs'))
    (nearby_plane_rank_le _ _ hs')

end P21481
