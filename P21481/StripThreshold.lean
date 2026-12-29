import P21481.StripSlab
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}
variable {v : OrthonormalBasis (Fin d) ℝ E} {K : Set E} {M : ℝ} (s : StripData v k M K)
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A uniform lower bound for the length of the sum of lifted normals. -/
theorem strip_threshold (hd : Module.finrank ℝ E = d) (hk : k < d)
    (hM : 0 < M) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ ∀ R : ℝ, 0 < R → R₀ ≤ R →
      ∀ (b : OrthonormalBasis (Fin d) ℝ E) (A : Set E) (u : StripData b k M A),
      (∀ x ∈ A, ‖x‖ ≤ C*R) → c*R^d ≤ μ.real A → δ ≤ ‖u.p‖ := by
  have hd1 : 1 ≤ d := by omega
  let F := 5^d * μ.real (ball (0:E) 1) * C^(d-1)
  have hf : 0 < F := by
    have h := ENNReal.toReal_pos (measure_ball_pos μ (0:E) one_pos).ne' measure_ball_ne_top
    unfold F
    simp only [measureReal_def]
    positivity
  refine ⟨c/(2*F*C),2*F*M/c,by positivity,?_⟩
  intro R hR hr b A u hA hvol
  have ht := hvol.trans (strip_slab u μ hk hM (mul_pos hC hR) hA)
  rw [hd,mul_pow C R] at ht
  have hi : c*R ≤ F*(M+C*R*‖u.p‖) := by
    apply le_of_mul_le_mul_right _ (pow_pos hR (d-1))
    rw [mul_assoc c,mul_comm R (R^(d-1)),← pow_succ,Nat.sub_add_cancel hd1]
    unfold F
    exact ht.trans (by ring_nf; exact le_rfl)
  apply (div_le_iff₀ (by positivity : 0 < 2*F*C)).mpr
  apply le_of_mul_le_mul_right _ hR
  linarith [(div_le_iff₀ hc).mp hr]
end P21481
