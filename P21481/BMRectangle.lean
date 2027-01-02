import P21481.OpenBrunnMinkowski
import Mathlib.Analysis.MeanInequalities
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise
namespace P21481
variable {ι : Type*} [Fintype ι]

def bmBox (l u : ι → ℝ) : Set (ι → ℝ) := {x | ∀ i, l i < x i ∧ x i < u i}

theorem bm_box_mass {l u : ι → ℝ} (h : ∀ i, l i < u i) :
    volume.real (bmBox l u) = ∏ i, (u i - l i) := by
  have he : bmBox l u = Set.univ.pi (fun i => Ioo (l i) (u i)) := by
    ext x
    simp [bmBox,Set.mem_pi,Set.mem_Ioo]
  rw [measureReal_def,he,Real.volume_pi_Ioo,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (sub_nonneg.mpr (h i).le)

omit [Fintype ι] in
theorem bm_mix_box {a b : ℝ}
    {l u p q : ι → ℝ} (hu : ∀ i, l i < u i) (hv : ∀ i, p i < q i)
    {S : Set (ι → ℝ)}
    (H : ∀ x ∈ bmBox l u, ∀ y ∈ bmBox p q, a • x + b • y ∈ S) :
    bmBox (a • l + b • p) (a • u + b • q) ⊆ S := by
  intro z hz
  have hp (i : ι) : 0 < a * (u i - l i) + b * (q i - p i) := by
    have h := hz i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
    linarith
  let t (i : ι) := (z i - (a*l i + b*p i)) / (a*(u i-l i)+b*(q i-p i))
  have ht (i : ι) : 0 < t i ∧ t i < 1 := by
    have h := hz i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
    exact ⟨div_pos (by linarith) (hp i), (div_lt_one (hp i)).mpr (by linarith)⟩
  let x (i : ι) := l i + t i * (u i - l i)
  let y (i : ι) := p i + t i * (q i - p i)
  have he : a • x + b • y = z := by
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,x,y]
    have he' : t i * (a*(u i-l i)+b*(q i-p i)) = z i - (a*l i+b*p i) :=
      div_mul_cancel₀ _ (hp i).ne'
    linarith
  rw [← he]
  exact H x (fun i => by dsimp [x]; constructor <;> nlinarith [ht i, hu i])
    y (fun i => by dsimp [y]; constructor <;> nlinarith [ht i, hv i])
end P21481
