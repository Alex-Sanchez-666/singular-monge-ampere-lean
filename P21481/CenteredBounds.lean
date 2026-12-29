import P21481.CentralFiber
import P21481.SectionVolumeGrowth
import P21481.FiberRadius
import P21481.StripData

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)

def centeredSection (n : ℕ) (v : ℝ) : Set E :=
  {x | q.a n + x ∈ blowupSection q n v}

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem centered_shape (hu : ContinuousOn u (closedBall (0:E) q.R))
    (n : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    IsCompact (centeredSection q n v) ∧ Convex ℝ (centeredSection q n v) ∧
      closedBall (0:E) 1 ⊆ centeredSection q n v := by
  let K := sectionAt (closedBall (0:E) q.R) u (v*q.t n)
  let H := (q.L n) ⁻¹' K
  have hk : IsCompact K := sectionAt_isCompact q.radius
    (mul_pos (zero_lt_one.trans_le hv) (q.heights n).1).le (Subset.refl _) hu
  have hh : IsCompact H := (q.L n).toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr hk
  have hc : Convex ℝ H := (sectionAt_convex _ _ _).linear_preimage (q.L n).toLinearMap
  refine ⟨(Homeomorph.addLeft (q.a n)).isCompact_preimage.mpr hh,?_,?_⟩
  · intro x hx y hy a c ha hc' he
    change q.a n + (a • x + c • y) ∈ H
    have ht := hc (show q.a n + x ∈ H from hx) (show q.a n + y ∈ H from hy) ha hc' he
    rwa [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul] at ht
  intro z hz
  apply sectionAt_mono (le_mul_of_one_le_left (q.heights n).1.le hv)
  exact q.innerBall n (by simpa [mem_closedBall,dist_eq_norm] using hz)

theorem centered_bounds (hd : Module.finrank ℝ E = d)
    (hu : ContinuousOn u (closedBall (0:E) q.R)) (h0 : u 0 = 0)
    (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z)
    (hma : ComparableMA μ (closedBall (0:E) q.R) u) :
    ∃ C c M : ℝ, 0 < C ∧ 0 < c ∧ 0 < M ∧ ∀ v : ℝ, 1 ≤ v → ∀ᶠ n in atTop,
      let R := v^(1/((d+1:ℕ):ℝ))
      let K := centeredSection q n v
      (∀ x ∈ K, ‖x‖ ≤ C*R) ∧ c*R^d ≤ μ.real K ∧
        Nonempty (StripData (q.p n).v q.k M K) := by
  obtain ⟨A,hA,H⟩ := long_section_bound q hu hn
  obtain ⟨c,hc,F⟩ := section_volume_growth q hd hu h0 hn hma
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  let m := 8*(d:ℝ)
  have hm : 0 < m := by unfold m; positivity
  refine ⟨(1+d*(A+d))*m+d*(A+d),c,2*m*(2*d+1),by positivity,hc,by positivity,?_⟩
  intro v hv
  filter_upwards [H v hv,F v hv,central_fiber q hd hu hn hma hv] with n hl hf hb
  intro R K
  obtain ⟨hk,hcv,hi⟩ := centered_shape q hu n hv
  have hr : 1 ≤ R := Real.one_le_rpow hv (by positivity)
  have hr0 := zero_lt_one.trans_le hr
  refine ⟨?_,?_,strip_data _ q.rankLt hk hcv (hi (mem_closedBall_self zero_le_one)) hm hb⟩
  · intro x hx
    have ht (i : Fin d) (h : i.val < q.k) : |⟪(q.p n).v i,x⟫| ≤ (A+d)*R := by
      have ha := hl (q.a n+x) hx i h
      rw [inner_add_right] at ha
      have hh := abs_real_inner_le_norm ((q.p n).v i) (q.a n)
      rw [(q.p n).v.norm_eq_one,one_mul] at hh
      change |⟪(q.p n).v i,q.a n⟫ + ⟪(q.p n).v i,x⟫| ≤ A*R at ha
      have hh' := hh.trans ((q.center n).trans (le_mul_of_one_le_right hd0.le hr))
      exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
        (abs_le.mp hh').1,(abs_le.mp hh').2])
    apply (fiber_radius _ hcv hi (by positivity) hb hx ht hd0).trans
    change (1+d*((A+d)*R))*m+d*((A+d)*R) ≤ _
    linarith [mul_le_mul_of_nonneg_right hr hm.le]
  have he : μ K = μ (blowupSection q n v) :=
    by
      change μ ((fun x => q.a n + x) ⁻¹' blowupSection q n v) = _
      simp_rw [add_comm (q.a n)]
      rw [measure_preimage_add_right]
  rw [← he] at hf
  have ht := ENNReal.toReal_mono (show μ K ≠ ∞ from hk.measure_lt_top.ne) hf
  rwa [ENNReal.toReal_ofReal (by positivity)] at ht
end P21481
