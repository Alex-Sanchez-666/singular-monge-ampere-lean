import P21481.PlaneLimitOfRotation
import P21481.SectionPlaneRotation
import P21481.SectionAxisBetween
import P21481.AxisRatioDecay
import P21481.NestedAxisContraction
open Set Metric Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} [NeZero d]

theorem section_plane_limit (u : E → ℝ) (hn : ∀ x, 0 ≤ u x)
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (p : ∀ s, PrincipalFrame (L s) d)
    (k : Fin d) (hk : 0 < k) {t H B C q η : ℝ}
    (ht : 0 < t) (hh : 1 < H) (hb : 0 < B) (hc : 0 < C) (hq : 0 < q) (he : 0 < η)
    (hi : ∀ s ≥ t, closedBall (a s) 1 ⊆ L s ⁻¹' sectionAt univ u s)
    (ho : ∀ s ≥ t, L s ⁻¹' sectionAt univ u s ⊆ closedBall 0 B)
    (hbig : 2 * (C * B^(d-1)) * B ≤ q)
    {c : ℝ} (hc' : 0 < c) :
    let ρ := fun s => (p s).l k / (p s).l 0
    ρ t ≤ η →
    (∀ s ≥ t, ρ s ≤ η →
      (∀ i < k, c * (p s).l 0 ≤ (p s).l i) ∧
      (∀ i < k, q * (p s).l i ≤ B * (p (H*s)).l i) ∧
      volumeFactor (L (H*s)) ≤ C * q^k.val * volumeFactor (L s)) →
    ∃ W : Submodule ℝ E, Module.finrank ℝ W = k.val ∧
      Tendsto (fun s => (longPlane (p s).w k.val).starProjection) atTop (𝓝 W.starProjection) := by
  intro ρ hstart hstep
  have hp := zero_lt_one.trans hh
  refine plane_limit_of_rotation (fun s => longPlane (p s).w k.val) ρ k.val ht hh
    (show 0 < 2*H*B^2/c by positivity) he (fun _ _ => long_plane_rank _ _) hstart ?_ ?_
  · intro s hs h
    have hu := le_mul_of_one_le_left (ht.trans_le hs).le hh.le
    obtain ⟨_,hl,hv⟩ := hstep s hs h
    exact nested_axis_contraction (p s) (p (H*s)) k hk hb hc hq (hi s hs)
      (sectionAt_mono hu) (ho _ (hs.trans hu)) hl hv hbig
  intro s hs h r hr
  exact section_plane_rotation (p s) (p r) k hn hh.le hb hc' hr (hi _ hs) (ho _ hs)
    (hi _ (hs.trans hr.1)) (ho _ (hs.trans hr.1)) (hstep s hs h).1

end P21481
