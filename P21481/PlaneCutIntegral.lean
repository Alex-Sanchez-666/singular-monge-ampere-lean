import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set
namespace P21481

theorem plane_cut_integral {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioi a)) :
    (∫ y in Ioi a, f y) = (∫ y in Ioc a b, f y) + ∫ y in Ioi b, f y := by
  have hd : Disjoint (Ioc a b) (Ioi b) :=
    disjoint_left.mpr fun _ hy hz => (not_lt_of_ge hy.2) hz
  have h1 := hf.mono_set (show Ioc a b ⊆ Ioi a from Ioc_subset_Ioi_self)
  have h2 := hf.mono_set (Ioi_subset_Ioi hab)
  rw [← Ioc_union_Ioi_eq_Ioi hab,setIntegral_union hd measurableSet_Ioi h1 h2]

theorem plane_cut_finite {H b : ℝ} {g a : ℝ → ℝ} (hh : 0 ≤ H) (hb : H ≤ b)
    (hl : IntegrableOn g (Ioc 0 H)) (he : IntegrableOn (g+a) (Ioi H))
    (ha : IntegrableOn a (Ioc H b)) :
    IntegrableOn g (Ioc 0 b) ∧
    (∫ y in Ioc 0 b, g y) = (∫ y in Ioc 0 H, g y) +
      (∫ y in Ioc H b, (g+a) y) - ∫ y in Ioc H b, a y := by
  have hi := he.mono_set (show Ioc H b ⊆ Ioi H from Ioc_subset_Ioi_self)
  have hg : IntegrableOn g (Ioc H b) := by simpa using hi.sub ha
  have hd : Disjoint (Ioc 0 H) (Ioc H b) :=
    disjoint_left.mpr fun _ hy hz => (not_lt_of_ge hy.2) hz.1
  rw [← Ioc_union_Ioc_eq_Ioc hh hb,setIntegral_union hd measurableSet_Ioc hl hg,
    integral_add' hg ha,← add_assoc,add_sub_cancel_right]
  exact ⟨hl.union hg,rfl⟩
end P21481
