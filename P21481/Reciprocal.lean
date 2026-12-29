import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The reciprocal-integral contradiction for median uniqueness

The height-mass estimate and finite reciprocal integral in section
`uniqueness.tex` cannot hold simultaneously. This module supplies the
analytic contradiction with an exact truncated antiderivative.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace P21481

/-- The borderline nonintegrable kernel after writing log(e/t)=1-log(t). -/
noncomputable def reciprocalLogKernel (t : ℝ) : ℝ :=
  (t * (1 - Real.log t))⁻¹

private theorem one_sub_log_pos {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    0 < 1 - Real.log t := by
  have := Real.log_nonpos ht.le ht1
  linarith

/-- The exact antiderivative on the positive unit interval. -/
theorem reciprocalLogKernel_hasDerivAt {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    HasDerivAt (fun x => -Real.log (1 - Real.log x))
      (reciprocalLogKernel t) t := by
  have h := (((Real.hasDerivAt_log (ne_of_gt ht)).const_sub 1).log
    (ne_of_gt (one_sub_log_pos ht ht1))).neg
  convert h using 1; simp [reciprocalLogKernel, div_eq_mul_inv, mul_comm]

/-- The integral on a truncated positive interval equals a logarithmic
difference, with no improper-integral convention. -/
theorem integral_reciprocalLogKernel {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ t in a..b, reciprocalLogKernel t =
      Real.log (1 - Real.log a) - Real.log (1 - Real.log b) := by
  have hcont : ContinuousOn reciprocalLogKernel (uIcc a b) := by
    intro t ht
    have ht' : t ∈ Icc a b := by simpa [uIcc_of_le hab] using ht
    have htpos : 0 < t := ha.trans_le ht'.1
    have htone : t ≤ 1 := ht'.2.trans hb
    exact ((continuousAt_id.mul
      (continuousAt_const.sub (Real.continuousAt_log (ne_of_gt htpos)))).inv₀
      (ne_of_gt (mul_pos htpos (one_sub_log_pos htpos htone)))).continuousWithinAt
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x => -Real.log (1 - Real.log x))
        (reciprocalLogKernel t) t := by
    intro t ht
    have ht' : t ∈ Icc a b := by simpa [uIcc_of_le hab] using ht
    exact reciprocalLogKernel_hasDerivAt (ha.trans_le ht'.1) (ht'.2.trans hb)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa only [sub_neg_eq_add, neg_add_eq_sub] using h

/-- The borderline reciprocal-log kernel is not integrable at zero.
The proof uses an explicit truncated interval whose integral exceeds
the alleged finite total integral. -/
theorem not_integrableOn_reciprocalLogKernel {T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) :
    ¬ IntegrableOn reciprocalLogKernel (Ioo 0 T) := by
  intro hi
  let b := T / 2
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hbT : b < T := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := hbT.le.trans hT1
  let L := 1 - Real.log b
  have hL : 0 < L := one_sub_log_pos hbpos hb1
  let I := ∫ t in Ioo 0 T, reciprocalLogKernel t
  let K := max I 0 + Real.log L + 1
  have hK : Real.log L < K := by
    have := le_max_right I 0
    dsimp [K]
    linarith
  have hKI : I + Real.log L < K := by
    have := le_max_left I 0
    dsimp [K]
    linarith
  let a := Real.exp (1 - Real.exp K)
  have ha : 0 < a := Real.exp_pos _
  have hab : a < b := by
    have hLex : L < Real.exp K := by
      rw [← Real.exp_log hL]
      exact Real.exp_lt_exp.mpr hK
    calc
      a < Real.exp (Real.log b) := by
        apply Real.exp_lt_exp.mpr
        dsimp [L] at hLex
        linarith
      _ = b := Real.exp_log hbpos
  have hloga : Real.log (1 - Real.log a) = K := by
    dsimp [a]
    rw [Real.log_exp]
    have heq : 1 - (1 - Real.exp K) = Real.exp K := by ring
    rw [heq, Real.log_exp]
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 T)] reciprocalLogKernel := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact inv_nonneg.mpr (mul_nonneg ht.1.le
      (one_sub_log_pos ht.1 (ht.2.le.trans hT1)).le)
  have hmon := setIntegral_mono_set hi hn
    (Filter.Eventually.of_forall (fun t (ht : t ∈ Ioc a b) =>
      (show t ∈ Ioo 0 T from ⟨ha.trans ht.1, ht.2.trans_lt hbT⟩)))
  rw [← intervalIntegral.integral_of_le hab.le,
    integral_reciprocalLogKernel ha hab.le hb1, hloga] at hmon
  change K - Real.log L ≤ I at hmon
  linarith

/-- The uniqueness proof's upper bound on height mass is incompatible
with a finite reciprocal integral. The height-mass geometry and
rearrangement estimate supplying these hypotheses are separate inputs. -/
theorem not_integrableOn_reciprocal_of_log_upper_bound
    {m : ℝ → ℝ} {T C : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (_hC : 0 < C)
    (hm : ∀ t ∈ Ioo 0 T, 0 < m t)
    (hupper : ∀ t ∈ Ioo 0 T,
      m t ≤ C * t * Real.log (Real.exp 1 / t)) :
    ¬ IntegrableOn (fun t => (m t)⁻¹) (Ioo 0 T) := by
  intro hi
  apply not_integrableOn_reciprocalLogKernel hT hT1
  refine (hi.const_mul C).mono' ?_ ?_
  · have hmeas : Measurable reciprocalLogKernel := by
      unfold reciprocalLogKernel
      fun_prop
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hden : 0 < t * (1 - Real.log t) :=
      mul_pos ht.1 (one_sub_log_pos ht.1 (ht.2.le.trans hT1))
    have hbound := hupper t ht
    rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt ht.1), Real.log_exp] at hbound
    have hdiv : 1 / (t * (1 - Real.log t)) ≤ C / m t := by
      apply (div_le_div_iff₀ hden (hm t ht)).mpr
      simpa [mul_assoc] using hbound
    change |reciprocalLogKernel t| ≤ C * (m t)⁻¹
    rw [abs_of_pos (show 0 < reciprocalLogKernel t from inv_pos.mpr hden)]
    simpa [reciprocalLogKernel, div_eq_mul_inv] using hdiv

/-- A logarithmic upper bound only near zero already prevents finite
reciprocal integral on any positive interval. -/
theorem not_integrableOn_reciprocal_of_local_log_upper_bound
    {m : ℝ → ℝ} {T δ C : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hC : 0 < C)
    (hm : ∀ t ∈ Ioo 0 δ, 0 < m t)
    (hupper : ∀ t ∈ Ioo 0 δ,
      m t ≤ C * t * Real.log (Real.exp 1 / t)) :
    ¬ IntegrableOn (fun t => (m t)⁻¹) (Ioo 0 T) := by
  intro hi
  let r := min T (min δ 1)
  have hr : 0 < r := lt_min hT (lt_min hδ zero_lt_one)
  have hrT : r ≤ T := min_le_left _ _
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  apply not_integrableOn_reciprocal_of_log_upper_bound hr hr1 hC
    (fun t ht => hm t ⟨ht.1, ht.2.trans_le hrδ⟩)
    (fun t ht => hupper t ⟨ht.1, ht.2.trans_le hrδ⟩)
  exact hi.mono_set (fun t ht => ⟨ht.1, ht.2.trans_le hrT⟩)

/-- The nonnegative reciprocal Lebesgue integral is infinite under the
height-mass bound. Measurability and strict positivity are explicit. -/
theorem lintegral_reciprocal_eq_top_of_log_upper_bound
    {m : ℝ → ℝ} {T C : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hC : 0 < C)
    (hmeas : Measurable m)
    (hm : ∀ t ∈ Ioo 0 T, 0 < m t)
    (hupper : ∀ t ∈ Ioo 0 T,
      m t ≤ C * t * Real.log (Real.exp 1 / t)) :
    ∫⁻ t in Ioo 0 T, ENNReal.ofReal ((m t)⁻¹) = ⊤ := by
  by_contra hne
  apply not_integrableOn_reciprocal_of_log_upper_bound hT hT1 hC hm hupper
  refine ⟨hmeas.inv.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal ?_).mpr (lt_top_iff_ne_top.mpr hne)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact inv_nonneg.mpr (hm t ht).le

/-- Threshold rearrangement for a density between zero and one.
The comparison set carries the same mass, and the weight is lower on
that set than on its complement. -/
theorem threshold_rearrangement
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {s : Set α} (hs : MeasurableSet s) (hsfinite : ν s ≠ ⊤)
    {f w : α → ℝ} {c : ℝ}
    (hf : Integrable f ν) (hfw : Integrable (fun x => w x * f x) ν)
    (hws : IntegrableOn w s ν)
    (hmass : ∫ x, f x ∂ν = ν.real s)
    (hside : ∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ 1 ∧
      (x ∈ s → w x ≤ c) ∧ (x ∉ s → c ≤ w x)) :
    ∫ x in s, w x ∂ν ≤ ∫ x, w x * f x ∂ν := by
  let g := s.indicator (fun _ : α => (1 : ℝ))
  have hg : Integrable g ν :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hsfinite)
  have hweq : (fun x => w x * g x) = s.indicator w := by
    funext x
    by_cases hx : x ∈ s <;> simp [g, indicator, hx]
  have hgw : Integrable (fun x => w x * g x) ν := by
    rw [hweq]
    exact (integrable_indicator_iff hs).mpr hws
  have hpoint : ∀ᵐ x ∂ν,
      w x * g x + c * (f x - g x) ≤ w x * f x := by
    filter_upwards [hside] with x hx
    by_cases hxs : x ∈ s
    · have hw := hx.2.2.1 hxs
      have hmul := mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr hw) (sub_nonpos.mpr hx.2.1)
      simp only [g, indicator_of_mem hxs] at *
      nlinarith
    · have hw := hx.2.2.2 hxs
      have hmul := mul_nonneg (sub_nonneg.mpr hw) hx.1
      simp only [g, indicator_of_notMem hxs] at *
      nlinarith
  have hcf : Integrable (fun x => c * (f x - g x)) ν := (hf.sub hg).const_mul c
  have hle := integral_mono_ae (hgw.add hcf) hfw hpoint
  change (∫ x, w x * g x + c * (f x - g x) ∂ν) ≤
    ∫ x, w x * f x ∂ν at hle
  rw [integral_add hgw hcf, integral_const_mul,
    integral_sub hf hg] at hle
  have hgi : ∫ x, g x ∂ν = ν.real s := by
    rw [show g = s.indicator (fun _ : α => (1 : ℝ)) from rfl,
      integral_indicator hs]
    simp
  rw [hmass, hgi, sub_self, mul_zero, add_zero, hweq, integral_indicator hs] at hle
  exact hle

/-- The weight integral used in the radial rearrangement. -/
theorem integral_inverseSquare {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (t ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => -x⁻¹) ((t ^ 2)⁻¹) t := by
    intro t ht
    have ht' : t ∈ Icc a b := by simpa [uIcc_of_le hab] using ht
    convert (hasDerivAt_inv (ne_of_gt (ha.trans_le ht'.1))).neg using 1; simp
  have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (uIcc a b) := by
    intro t ht
    have ht' : t ∈ Icc a b := by simpa [uIcc_of_le hab] using ht
    exact ((continuousAt_id.pow 2).inv₀
      (pow_ne_zero _ (ne_of_gt (ha.trans_le ht'.1)))).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa only [sub_neg_eq_add, neg_add_eq_sub] using h

/-- The radial rearrangement immediately before Tonelli in the manuscript.
A density bounded by one with mass `b-m` has inverse-square moment at
least `1/m-1/b`. This real-integral version assumes the moment is finite. -/
theorem radial_inverseSquare_rearrangement
    {f : ℝ → ℝ} {m b : ℝ} (hm : 0 < m) (hmb : m ≤ b)
    (hf : IntegrableOn f (Ioc 0 b))
    (hfw : IntegrableOn (fun t => (t ^ 2)⁻¹ * f t) (Ioc 0 b))
    (hmass : ∫ t in Ioc 0 b, f t = b - m)
    (hbounded : ∀ᵐ t ∂volume.restrict (Ioc 0 b), 0 ≤ f t ∧ f t ≤ 1) :
    m⁻¹ - b⁻¹ ≤ ∫ t in Ioc 0 b, (t ^ 2)⁻¹ * f t := by
  have hsub : Ioc m b ⊆ Ioc (0 : ℝ) b :=
    fun t ht => ⟨hm.trans ht.1, ht.2⟩
  have hrestrict := Measure.restrict_restrict_of_subset
    (μ := (volume : Measure ℝ)) hsub
  have hmeasure : (volume.restrict (Ioc (0 : ℝ) b)) (Ioc m b) =
      ENNReal.ofReal (b - m) := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub,
      Real.volume_Ioc]
  have hreal : (volume.restrict (Ioc (0 : ℝ) b)).real (Ioc m b) = b - m := by
    rw [Measure.real, hmeasure, ENNReal.toReal_ofReal (sub_nonneg.mpr hmb)]
  have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (uIcc m b) := by
    intro t ht
    have ht' : t ∈ Icc m b := by simpa [uIcc_of_le hmb] using ht
    exact ((continuousAt_id.pow 2).inv₀
      (pow_ne_zero _ (ne_of_gt (hm.trans_le ht'.1)))).continuousWithinAt
  have hws : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioc m b)
      (volume.restrict (Ioc 0 b)) := by
    unfold IntegrableOn
    rw [hrestrict]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hmb).mp hcont.intervalIntegrable
  have hside : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) b),
      0 ≤ f t ∧ f t ≤ 1 ∧
      (t ∈ Ioc m b → (t ^ 2)⁻¹ ≤ (m ^ 2)⁻¹) ∧
      (t ∉ Ioc m b → (m ^ 2)⁻¹ ≤ (t ^ 2)⁻¹) := by
    filter_upwards [hbounded, ae_restrict_mem measurableSet_Ioc] with t hf' ht
    refine ⟨hf'.1, hf'.2, ?_, ?_⟩
    · intro htm
      exact (inv_le_inv₀ (sq_pos_of_pos ht.1) (sq_pos_of_pos hm)).mpr
        ((sq_le_sq₀ hm.le ht.1.le).mpr htm.1.le)
    · intro htm
      have htm' : t ≤ m := by
        by_contra hn
        exact htm ⟨lt_of_not_ge hn, ht.2⟩
      exact (inv_le_inv₀ (sq_pos_of_pos hm) (sq_pos_of_pos ht.1)).mpr
        ((sq_le_sq₀ ht.1.le hm.le).mpr htm')
  have hres := threshold_rearrangement measurableSet_Ioc
    (by rw [hmeasure]; exact ENNReal.ofReal_ne_top) hf hfw hws
    (hmass.trans hreal.symm) hside
  change (∫ t, (t ^ 2)⁻¹ ∂(volume.restrict (Ioc 0 b)).restrict (Ioc m b)) ≤ _ at hres
  rw [hrestrict] at hres
  rw [← intervalIntegral.integral_of_le hmb, integral_inverseSquare hm hmb] at hres
  exact hres

end P21481
