import P21481.PoleInverseBound
import P21481.ShortTail
import P21481.PoleMass
import P21481.BandPacking
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem moving_pole_packing (hd : Module.finrank ℝ E = d) (hd' : 1 < d)
    (w : OrthonormalBasis (Fin d) ℝ E) (T : E ≃ₗ[ℝ] E)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (N : ℕ)
    (ht : ∀ x ∈ shortTail w 1 b, ‖T (w 0)‖ ≤ b^N * ‖T x‖) :
    (N : ℝ≥0∞) * (ENNReal.ofReal ((2:ℝ)^(1-(d:ℝ))) *
      singularRadialMeasure μ (T '' shortTail w 1 b)) ≤
      singularRadialMeasure μ (T '' ball (0:E) 1) := by
  let G := shortTail w 1 b
  have ho : IsOpen G := tail_open _ _ _
  have hz : (0:E) ∉ G := by
    rintro ⟨_,i,_,h⟩
    simp only [inner_zero_right,abs_zero] at h
    exact (not_lt_of_ge hb.le) h
  choose S hS H using fun j : Fin N => pole_map hd hd' w (pow_pos hb j.val)
  have hle (j : Fin N) := pow_le_one₀ hb.le hb' (n:=j.val)
  let F := fun j : Fin N => T '' (S j '' G)
  apply band_packing (singularRadialMeasure μ) F
  · intro j
    apply pole_mass μ hd hd'.le T (S j) ho hz (pow_pos hb j.val) (hS j)
    intro x hx
    exact pole_inverse_bound T (w.norm_eq_one 0) hx.1.le (pow_pos hb j.val) (hle j)
      ((ht x hx).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hb.le hb' j.isLt.le) (norm_nonneg _))) (H j x)
  · intro j
    have hT : IsOpenMap T := T.toContinuousLinearEquiv.toHomeomorph.isOpenMap
    have hSj : IsOpenMap (S j) := (S j).toContinuousLinearEquiv.toHomeomorph.isOpenMap
    exact (hT _ (hSj _ ho)).measurableSet
  · intro j
    apply image_mono
    rintro _ ⟨x,hx,rfl⟩
    exact (tail_band w one_pos (pow_pos hb j.val) (hle j) hx (H j x)).1
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,he⟩
  obtain ⟨l,hl,hh⟩ := (tail_band w one_pos (pow_pos hb i.val) (hle i) hx (H i x)).2.2
  have hy' := (tail_band w one_pos (pow_pos hb j.val) (hle j) hy (H j y)).2.1 l hl
  rw [T.injective he] at hy'
  have hpow : b^j.val ≤ b^(i.val+1) := pow_le_pow_of_le_one hb.le hb' hij
  rw [pow_succ] at hpow
  exact (not_lt_of_ge (hy'.trans hpow)) hh
end P21481
