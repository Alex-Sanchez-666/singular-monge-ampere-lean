import P21481.PlaneTransverseSection
import P21481.PlaneTransverseInner
import P21481.PlaneSlopeHeight
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem plane_transverse_slope (hd : Module.finrank ℝ E = d) (hd2 : d = 2)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : k.val = 1)
    (hs : AxisSplitting u.f L p k)
    (V : Submodule ℝ E)
    (hv : Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection))
    (hg : Tendsto (fun r => Real.log (sphereMaximum u.f r)/Real.log r) atTop (𝓝 2))
    (n : ℕ) (hn : 0 < n) :
    ∃ A > (0:ℝ), ∀ x : E, ∀ y ∈ slopes univ u.f x, ∀ w : Vᗮ, ‖w‖ = 1 →
      |⟪y,(w:E)⟫|^n ≤ A*(1+‖x‖) := by
  let δ := 1/(9*(n:ℝ))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : δ < 1/4 := by
    unfold δ
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨M,hM,he⟩ := plane_transverse_section hd hd2 u hu L a hf p k hk hs hδ hsmall V hv
  obtain ⟨T,hT⟩ := eventually_atTop.1 he
  obtain ⟨K,hK,hb⟩ := plane_slope_height u.convex u.nonneg hg T
  refine ⟨(M*K^(3*δ))^n,by positivity,?_⟩
  intro x y hy w hw
  have hx : 0 < 1+‖x‖ := by positivity
  have h1 := (plane_transverse_inner V w hw y).trans
    (hT _ (hb x).1 y ((hb x).2 hy))
  apply (pow_le_pow_left₀ (abs_nonneg _) h1 n).trans_eq
  rw [Real.mul_rpow hK.le (by positivity),← mul_assoc,mul_pow,
    ← Real.rpow_mul_natCast (by positivity),← Real.rpow_natCast_mul hx.le]
  rw [show ((3:ℕ):ℝ) * (3*δ*(n:ℝ)) = 1 by unfold δ; push_cast; field_simp; ring,Real.rpow_one]
end P21481
