import P21481.PlaneSourceNear
import P21481.PlanePhiSmallDecay
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


def planeRadius (z : ℝ × ℝ) := 1+Real.sqrt z.1+|z.2|
def planeShell (t : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ t^4 ≤ 16*planeRadius z ∧ planeRadius z ≤ t^4}
def planeBlock (L : ℝ) := Ioc (0:ℝ) (L^2) ×ˢ Icc (-L) L

theorem plane_shell_subset (t : ℝ) : planeShell t ⊆ planeBlock (t^4) := by
  rintro ⟨y,p⟩ ⟨hy,_,hr⟩
  change 1+Real.sqrt y+|p| ≤ t^4 at hr
  have hs : Real.sqrt y ≤ t^4 := by linarith [abs_nonneg p]
  exact ⟨⟨hy,(Real.sqrt_le_iff.mp hs).2⟩,abs_le.mp (by linarith [Real.sqrt_nonneg y])⟩

theorem plane_shell_cover : (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) ⊆
    ⋃ n : ℕ, planeShell ((2:ℝ)^n) := by
  intro z hz
  have h : ∃ n : ℕ, planeRadius z ≤ ((2:ℝ)^n)^4 := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (planeRadius z) (show (1:ℝ) < 2^4 by norm_num)
    exact ⟨n,by rw [← pow_mul,Nat.mul_comm,pow_mul]; exact hn.le⟩
  let n := Nat.find h
  refine mem_iUnion.mpr ⟨n,hz.1,?_,Nat.find_spec h⟩
  by_cases hn : n = 0
  · rw [hn,pow_zero,one_pow]
    unfold planeRadius
    linarith [Real.sqrt_nonneg z.1,abs_nonneg z.2]
  have hp : ((2:ℝ)^(n-1))^4 < planeRadius z :=
    lt_of_not_ge (Nat.find_min h (show n-1 < n by omega))
  have he : (2:ℝ)^n = 2^(n-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [he,mul_pow]
  linarith

end
end P21481
