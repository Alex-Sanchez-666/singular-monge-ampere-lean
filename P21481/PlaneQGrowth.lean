import P21481.PlaneCoordinates
import P21481.PlaneArsinh
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

def PlaneHorizontalGrowth (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ b > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ p y, |y| ≤ b → |T p y| ≤ A*(1+|p|)^2

theorem planeQ_growth {T : ℝ → ℝ → ℝ} (h : PlaneHorizontalGrowth T) (a : ℝ) (ha : 0 < a)
    (b : ℝ) (hab : a ≤ b) :
    ∃ D : ℝ, ∀ y ∈ Icc a b, ∀ p, |planeQ T y p| ≤ D*(1+|p|)^2 := by
  obtain ⟨A,hA,hb⟩ := h b (ha.trans_le hab)
  refine ⟨A/a,?_⟩
  intro y hy p
  have h1 (t : ℝ) (ht : |t| = y) :
      |planeAsinh T t p| ≤ A/a*(1+|p|)^2 := by
    unfold planeAsinh
    refine (plane_arsinh_le _).trans ?_
    rw [abs_div,abs_abs,ht,div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (hb p t (ht.le.trans hy.2)) ha hy.1
  rw [planeQ,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he := abs_of_pos (ha.trans_le hy.1)
  have ht := (abs_add_le _ _).trans (add_le_add (h1 y he) (h1 (-y) (by rw [abs_neg,he])))
  linarith only [ht]

end
end P21481
