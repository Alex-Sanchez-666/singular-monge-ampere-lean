import P21481.ShortTail
import P21481.PoleBound
import P21481.PoleMass
import P21481.BandPacking
import P21481.TailGap
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)

/-- For any prescribed number of bands, the same threshold works for all
paired maps. The packing also covers a one-dimensional long subspace. -/
theorem tail_packing (hd : Module.finrank ℝ E = d) {b : ℝ} (hb : 0 < b)
    (hb' : b ≤ 1) (N : ℕ) :
    ∀ᶠ n in atTop, ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      (N : ℝ≥0∞) * (ENNReal.ofReal ((2:ℝ)^(1-(d:ℝ))) *
        singularRadialMeasure μ (T '' shortTail (q.p n).v q.k b)) ≤
      singularRadialMeasure μ (T '' ball (0:E) 1) := by
  have hk := q.rankPos
  have hd' : 1 < d := lt_of_le_of_lt hk q.rankLt
  filter_upwards [tail_gap q hb N] with n hn
  intro T hp
  let p := q.p n
  let G := shortTail p.v q.k b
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
    apply pole_bound p (q.heights n).1 hp (pow_pos hb j.val) (hle j) hx.le i _ (H j x)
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
