import P21481.CenteredBounds
import P21481.StripVolume
import P21481.StripThreshold
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)


theorem bounded_direction (hd : Module.finrank ℝ E = d)
    (hu : ContinuousOn u (closedBall (0:E) q.R)) (h0 : u 0 = 0)
    (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z)
    (hma : ComparableMA μ (closedBall (0:E) q.R) u) :
    ∃ A B v₀ : ℝ, 0 < A ∧ 0 < B ∧ ∀ v : ℝ, v₀ ≤ v → 1 ≤ v → ∀ᶠ n in atTop,
      let R := v^(1/((d+1:ℕ):ℝ))
      let K := blowupSection q n v
      ∃ e : E, ‖e‖ = 1 ∧ (∀ i : Fin d, q.k ≤ i.val → ⟪(q.p n).v i,e⟫ = 0) ∧
        (∀ y ∈ K, ‖y‖ ≤ A*R ∧ ⟪y,e⟫ ≤ A) ∧
        μ {y ∈ K | -A ≤ ⟪y,e⟫} ≤ ENNReal.ofReal (B*R^(q.k-1)) := by
  obtain ⟨C,c,M,hC,hc,hM,H⟩ := centered_bounds q hd hu h0 hn hma
  obtain ⟨δ,R₀,hδ,F⟩ := strip_threshold μ hd q.rankLt hM hC hc
  obtain ⟨v₀,hv₀⟩ := eventually_atTop.1 $ tendsto_atTop.1
    (tendsto_rpow_atTop (by positivity : 0 < 1/((d+1:ℕ):ℝ))) R₀
  let A := C + M/δ + d
  have hA : 0 < A := by unfold A; positivity
  let J := A+(d:ℝ)
  have hJ : 0 < J := by unfold J; positivity
  let W := closedBall (0:E) (d*(C+M+M*J+J))
  have hw : 0 ≤ μ.real W := measureReal_nonneg
  refine ⟨A,2*(μ.real W+1),v₀,hA,by positivity,?_⟩
  intro v hv' hv
  filter_upwards [H v hv] with n h
  intro R K
  have hR : 1 ≤ R := Real.one_le_rpow hv (by positivity)
  have hR0 := zero_lt_one.trans_le hR
  obtain ⟨hb,hvol,⟨s⟩⟩ := h
  have hlow := F R hR0 (hv₀ v hv') _ _ s hb hvol
  have hp := hδ.trans_le hlow
  let e := ‖s.p‖⁻¹ • s.p
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  have hl (i : Fin d) (hi : q.k ≤ i.val) : ⟪(q.p n).v i,e⟫ = 0 := by
    unfold e
    rw [real_inner_smul_right,s.long i hi,mul_zero]
  have ha : |⟪q.a n,e⟫| ≤ d := (abs_real_inner_le_norm _ _).trans
    (by rw [he,mul_one]; exact q.center n)
  have hs (x : E) (hx : x ∈ centeredSection q n v) : ⟪x,e⟫ ≤ M/δ := by
    unfold e
    rw [real_inner_smul_right,← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (s.support x hx) hp.le).trans
      (div_le_div_of_nonneg_left hM.le hδ hlow)
  refine ⟨e,he,hl,?_,?_⟩
  · intro y hy
    have hx : y-q.a n ∈ centeredSection q n v := by
      change q.a n + (y-q.a n) ∈ K
      rwa [add_sub_cancel]
    constructor
    · apply (norm_le_norm_sub_add y (q.a n)).trans
      apply (add_le_add (hb _ hx) (q.center n)).trans
      change C*R+d ≤ A*R
      unfold A
      linarith [mul_le_mul_of_nonneg_left hR (show 0 ≤ M/δ+d by positivity),
        div_pos hM hδ]
    have ht := hs _ hx
    rw [inner_sub_left] at ht
    unfold A
    linarith [(abs_le.mp ha).2]
  let S := {y ∈ K | -A ≤ ⟪y,e⟫}
  let P := (fun x => x+q.a n) ⁻¹' S
  have hP : P ⊆ centeredSection q n v := by
    intro x hx
    change q.a n+x ∈ K
    rw [add_comm]
    exact hx.1
  have hj (x : E) (hx : x ∈ P) : |⟪x,e⟫| ≤ J := by
    have ht : -A ≤ ⟪x+q.a n,e⟫ := hx.2
    rw [inner_add_left] at ht
    have hu' := hs x (hP hx)
    unfold J
    unfold A at ht ⊢
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).2],by linarith [Nat.cast_nonneg (α:=ℝ) d]⟩
  have ht := strip_volume s μ q.rankPos q.rankLt (centered_shape q hu n hv).2.2
    hR0 hC hM hJ hb he hl (smul_inv_smul₀ hp.ne' s.p).symm hP hj
  have ht' : μ P = μ S := measure_preimage_add_right μ (q.a n) S
  rw [ht'] at ht
  apply ht.trans
  have hw' : μ W ≤ ENNReal.ofReal (μ.real W+1) := by
    have hh := ENNReal.ofReal_le_ofReal (show μ.real W ≤ μ.real W+1 by linarith)
    rw [measureReal_def,ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne] at hh
    exact hh
  apply (mul_le_mul_of_nonneg_left hw' bot_le).trans
  rw [← ENNReal.ofReal_mul (by positivity),mul_right_comm]
end P21481
