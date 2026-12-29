import P21481.GaugeGradient
import P21481.AngularTail
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

theorem angular_gradient_extension {a l : ℕ} {q : E → ℝ} {m : ℝ}
    (ha : 0 < a) (hl : 2 ≤ l) (hm : m < 1) (ho : IsOpen W)
    (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hW : ∀ z, z ∈ W ↔ q z < 1) (hcont : Continuous q)
    (hs : ∀ z, 0 < q z → ContDiffAt ℝ ∞ q z)
    (hr : ∀ z, ∀ r : ℝ, 0 < r → q (r • z) = r^2*q z)
    (he : ∀ z ∈ W, m < q z → k z = (1-q z)^(-(l:ℝ)⁻¹)) :
    ∃ (U : Set E) (G : E × ℝ → E), IsOpen U ∧ frontier W ⊆ U ∧
      (∀ z ∈ U, 0 < q z ∧ m < q z) ∧
      (∀ z ∈ closure W ∩ U, let x := (z,(1-q z)^((l:ℝ)⁻¹))
        ContDiffAt ℝ ∞ G x ∧ G x ≠ 0) ∧
      (∀ z ∈ W ∩ U, G (z,(1-q z)^((l:ℝ)⁻¹)) =
        (1-q z)^((l:ℝ)⁻¹) • gradient (angularIntegral a k) z) ∧
      ∀ z ∈ frontier W, G (z,0) = (1/2:ℝ) • gradient q z := by
  obtain ⟨s,hs0,hs1,hsm⟩ := radial_cut hm
  let b := (a:ℝ)/2
  let P := fun z => (q z)^(-b)
  let R := regularPart a l s q k
  let G := scaledGradientModel l b R P q
  let D := fun z => (z,(1-q z)^((l:ℝ)⁻¹))
  let T := {z | 0 < q z ∧ m < s^2*q z ∧ s^2*q z < 1}
  have hT : IsOpen T := (isOpen_lt continuous_const hcont).inter
    ((isOpen_lt continuous_const (continuous_const.mul hcont)).inter
      (isOpen_lt (continuous_const.mul hcont) continuous_const))
  have hD : Continuous D := continuous_id.prodMk
    ((continuous_const.sub hcont).rpow_const fun _ => Or.inr (by positivity))
  have hle : ∀ z ∈ closure W, q z ≤ 1 :=
    closure_minimal (fun z hz => ((hW z).mp hz).le) (isClosed_le hcont continuous_const)
  have hfront : ∀ z ∈ frontier W, q z = 1 := by
    intro z hz
    rw [frontier,ho.interior_eq] at hz
    exact le_antisymm (hle z hz.1) (not_lt.mp fun h => hz.2 ((hW z).mpr h))
  have hT' : frontier W ⊆ T := by
    intro z hz
    simp only [T,mem_ofPred_eq,hfront z hz,mul_one]
    exact ⟨one_pos,hsm,by nlinarith⟩
  have hdata (z : E) (hz : z ∈ T) :
      ContDiffAt ℝ ∞ R z ∧ ContDiffAt ℝ ∞ P z ∧ ContDiffAt ℝ ∞ q z := by
    have hd := hs z hz.1
    have hw := (hW (s • z)).mpr (by rw [hr z s hs0]; exact hz.2.2)
    exact ⟨regularPart_smooth a hl ho hc h0 hk hw hd hz.1
      ⟨mul_pos (pow_pos hs0 _) hz.1,hz.2.2⟩,hd.rpow_const_of_ne hz.1.ne',hd⟩
  have hG (z : E) (hz : z ∈ closure W) (ht : z ∈ T) : ContDiffAt ℝ ∞ G (D z) := by
    obtain ⟨h1,h2,h3⟩ := hdata z ht
    have hh := sub_nonneg.mpr (hle z hz)
    exact scaledGradient_smooth hl b h1 h2 h3 ht.1
      ⟨lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Real.rpow_nonneg hh _),
        Real.rpow_lt_one hh (sub_lt_self _ ht.1) (by positivity)⟩
  let U := T ∩ interior {z | G (D z) ≠ 0}
  have hbd (z : E) (hz : z ∈ frontier W) : G (z,0) = (1/2:ℝ) • gradient q z :=
    scaledGradient_boundary l b R (hfront z hz)
  refine ⟨U,G,hT.inter isOpen_interior,?_,?_,?_,?_,hbd⟩
  · intro z hz
    refine ⟨hT' hz,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hne : G (D z) ≠ 0 := by
      have hd : D z = (z,0) := by
        simp [D,hfront z hz,Real.zero_rpow (by positivity : (l:ℝ)⁻¹ ≠ 0)]
      rw [hd,hbd z hz]
      exact smul_ne_zero (by norm_num) (gauge_gradient_ne
        ((hdata z (hT' hz)).2.2.differentiableAt (by simp)) (hr z) (hfront z hz))
    exact ((hG z hz.1 (hT' hz)).continuousAt.comp hD.continuousAt).eventually_ne hne
  · intro z hz
    exact ⟨hz.1.1,hz.1.2.1.trans_le
      (mul_le_of_le_one_left hz.1.1.le (pow_le_one₀ hs0.le hs1.le))⟩
  · intro z hz
    exact ⟨hG z hz.1 hz.2.1,interior_subset hz.2.2⟩
  intro z hz
  obtain ⟨h1,h2,h3⟩ := hdata z hz.2.1
  refine scaledGradient_eq hl b (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))
    (h3.differentiableAt (by simp)) ⟨hz.2.1.1,(hW z).mp hz.1⟩ ?_
  filter_upwards [ho.mem_nhds hz.1,hT.mem_nhds hz.2.1] with y hy hty
  apply angular_tail_identity ha hl hc h0 hy hk.continuousOn hs0 hs1.le hty.1 ((hW y).mp hy)
  intro r h
  have hr0 := hs0.trans_le h.1
  have hy' := segment_mem_domain hc h0 hy (show r ∈ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le zero_le_one]; exact ⟨hr0.le,h.2⟩)
  have hh : m < q (r • y) := by
    rw [hr y r hr0]
    exact hty.2.1.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0.le h.1 _) hty.1.le)
  rw [he _ hy' hh,hr y r hr0]
end P21481
