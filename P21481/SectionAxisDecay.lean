import P21481.SectionAxisBetween
import P21481.AxisRatioDecay
import P21481.NestedAxisContraction
open Set Metric
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} [NeZero d]

theorem section_axis_decay (u : E → ℝ) (hn : ∀ x, 0 ≤ u x)
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (p : ∀ s, PrincipalFrame (L s) d)
    (k : Fin d) (hk : 0 < k) {t H B C q η : ℝ}
    (ht : 0 < t) (hh : 1 < H) (hb : 0 < B) (hc : 0 < C) (hq : 0 < q) (he : 0 < η)
    (hi : ∀ s ≥ t, closedBall (a s) 1 ⊆ L s ⁻¹' sectionAt univ u s)
    (ho : ∀ s ≥ t, L s ⁻¹' sectionAt univ u s ⊆ closedBall 0 B)
    (hbig : 2 * (C * B^(d-1)) * B ≤ q) :
    let ρ := fun s => (p s).l k / (p s).l 0
    ρ t ≤ η →
    (∀ s ≥ t, ρ s ≤ η →
      (∀ i < k, q * (p s).l i ≤ B * (p (H*s)).l i) ∧
      volumeFactor (L (H*s)) ≤ C * q^k.val * volumeFactor (L s)) →
    ∃ ν > (0:ℝ), ∃ D > (0:ℝ), ∀ s ≥ t, ρ s ≤ D * s^(-ν) := by
  intro ρ hstart hstep
  have hp := zero_lt_one.trans hh
  apply axis_ratio_decay hh ht he (show 0 < H*B*B by positivity) hstart
  · intro s hs h
    have hu := le_mul_of_one_le_left (ht.trans_le hs).le hh.le
    obtain ⟨hl,hv⟩ := hstep s hs h
    exact nested_axis_contraction (p s) (p (H*s)) k hk hb hc hq (hi s hs)
      (sectionAt_mono hu) (ho _ (hs.trans hu)) hl hv hbig
  intro s hs _ r hr
  exact section_axis_between (p s) (p r) k hn hh.le hb hr (hi _ hs) (ho _ hs)
    (hi _ (hs.trans hr.1)) (ho _ (hs.trans hr.1))

end P21481
