import P21481.CoreOfRankBound
import P21481.TailSmall
import P21481.TubeSupport
import P21481.RankDilation
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem frame_tail_packing (hd : Module.finrank ℝ E = d) {b : ℝ} (hb : 0 < b)
    (hb' : b ≤ 1) (N : ℕ) {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
    (k : Fin d) (hk : 0 < k.val) (hgap : p.l k / p.l 0 ≤ b^N * b)
    {t : ℝ} (ht : 0 < t) (T : E ≃ₗ[ℝ] E) (hp : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) :
    (N : ℝ≥0∞) * (ENNReal.ofReal ((2:ℝ)^(1-(d:ℝ))) *
      singularRadialMeasure μ (T '' shortTail p.v k.val b)) ≤
    singularRadialMeasure μ (T '' ball (0:E) 1) := by
  have hd' : 1 < d := lt_of_le_of_lt hk k.isLt
  have hn (i : Fin d) (hi : k.val ≤ i.val) : p.l i / p.l 0 ≤ b^N*b :=
    (div_le_div_of_nonneg_right (p.order (show k ≤ i from hi)) (p.pos 0).le).trans hgap
  let G := shortTail p.v k.val b
  have ho : IsOpen G := tail_open _ _ _
  have hz : (0:E) ∉ G := by
    rintro ⟨_,i,_,h⟩
    simp only [inner_zero_right,abs_zero] at h
    exact (not_lt_of_ge hb.le) h
  choose S hS H using fun j : Fin N =>
    pole_map hd hd' p.v (pow_pos hb j.val)
  have hle (j : Fin N) := pow_le_one₀ hb.le hb' (n:=j.val)
  let F := fun j : Fin N => T '' (S j '' G)
  apply band_packing (singularRadialMeasure μ) F
  · intro j
    apply pole_mass μ hd hd'.le T (S j) ho hz (pow_pos hb j.val) (hS j)
    intro x hx
    obtain ⟨hx,i,hi,hh⟩ := hx
    apply pole_bound p ht hp (pow_pos hb j.val) (hle j) hx.le i _ (H j x)
    exact (hn i hi).trans (mul_le_mul (pow_le_pow_of_le_one hb.le hb' j.isLt.le)
      hh.le hb.le (pow_pos hb _).le)
  · intro j
    have hT : IsOpenMap T := T.toContinuousLinearEquiv.toHomeomorph.isOpenMap
    have hSj : IsOpenMap (S j) := (S j).toContinuousLinearEquiv.toHomeomorph.isOpenMap
    exact (hT _ (hSj _ ho)).measurableSet
  · intro j
    apply image_mono
    rintro _ ⟨x,hx,rfl⟩
    exact (tail_band p.v hk (pow_pos hb j.val) (hle j) hx (H j x)).1
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,he⟩
  obtain ⟨l,hl,hh⟩ := (tail_band p.v hk (pow_pos hb i.val) (hle i) hx (H i x)).2.2
  have hy' := (tail_band p.v hk (pow_pos hb j.val) (hle j) hy (H j y)).2.1 l hl
  rw [T.injective he] at hy'
  have hpow : b^j.val ≤ b^(i.val+1) := pow_le_pow_of_le_one hb.le hb' hij
  rw [pow_succ] at hpow
  exact (not_lt_of_ge (hy'.trans hpow)) hh
end P21481
