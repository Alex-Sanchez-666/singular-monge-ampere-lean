import P21481.CutMass
import P21481.EntireDual
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem chord_min {f : E → ℝ} (hc : ∀ t, Convex ℝ {x | t ≤ f x})
    (x h : E) {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    min (f (x + (i:ℝ) • h)) (f (x + (k:ℝ) • h)) ≤ f (x + (j:ℝ) • h) := by
  have h1 : (i:ℝ) < j := by exact_mod_cast hij
  have h2 : (j:ℝ) < k := by exact_mod_cast hjk
  have hd := sub_pos.mpr (h1.trans h2)
  let a := ((k:ℝ)-j)/(k-i)
  let b := ((j:ℝ)-i)/(k-i)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h2.le) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h1.le) hd.le
  have hab : a + b = 1 := by unfold a b; rw [← add_div]; field_simp; ring
  have he : a * i + b * k = (j:ℝ) := by unfold a b; field_simp; ring
  let t := min (f (x + (i:ℝ) • h)) (f (x + (k:ℝ) • h))
  have hi : x + (i:ℝ) • h ∈ {z | t ≤ f z} := by simp [t]
  have hk : x + (k:ℝ) • h ∈ {z | t ≤ f z} := by simp [t]
  have hh := hc t hi hk ha hb hab
  rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul,
    hab,one_smul,he] at hh
  exact hh

end P21481
