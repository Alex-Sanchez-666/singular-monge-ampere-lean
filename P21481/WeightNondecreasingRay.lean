import P21481.ProjectedEquation
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped ENNReal

omit [FiniteDimensional ℝ E] in
theorem concave_nonnegative_ray {O : Set E} {f : E → ℝ}
    (hc : ConcaveOn ℝ O f) (hn : ∀ x ∈ O, 0 ≤ f x)
    {p v : E} (hp : p ∈ O) (hr : ∀ t : ℝ, 0 < t → p+t • v ∈ O) :
    f p ≤ f (p+v) := by
  by_contra! h
  let a := (f p - f (p+v))/(2*f p)
  have hv : 0 ≤ f (p+v) := hn _ (by simpa using hr 1 one_pos)
  have hp' := hv.trans_lt h
  have ha : 0 < a := div_pos (sub_pos.mpr h) (by positivity)
  have hb : a < 1 := by unfold a; rw [div_lt_one (by positivity)]; linarith
  have he : a * (2*f p) = f p - f (p+v) := div_mul_cancel₀ _ (by positivity)
  have hq := hr _ (inv_pos.mpr ha)
  have hh := hc.2 hp hq (sub_nonneg.mpr hb.le) ha.le (sub_add_cancel 1 a)
  rw [smul_add,smul_inv_smul₀ ha.ne',← add_assoc,← add_smul,sub_add_cancel,one_smul,
    smul_eq_mul,smul_eq_mul] at hh
  linarith [mul_nonneg ha.le (hn _ hq)]

omit [FiniteDimensional ℝ E] in
theorem weight_nondecreasing_ray {O : Set E} {w : E → ℝ≥0∞} {α : ℝ} (ha : 0 < α)
    (hc : ConcaveOn ℝ O (fun z => (w z).toReal ^ α))
    (hf : ∀ z ∈ O, w z ≠ ∞)
    {p v : E} (hp : p ∈ O) (hr : ∀ t : ℝ, 0 < t → p+t • v ∈ O) :
    w p ≤ w (p+v) := by
  have h := concave_nonnegative_ray hc (fun _ _ => by positivity) hp hr
  exact (ENNReal.toReal_le_toReal (hf _ hp) (hf _ (by simpa using hr 1 one_pos))).mp
    ((Real.rpow_le_rpow_iff (by positivity) (by positivity) ha).mp h)

end P21481
