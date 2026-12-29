import P21481.AxisSequence
import P21481.AxisSplit
open Set Filter Topology
namespace P21481
variable {d : ℕ} [NeZero d]

/-- A critical diameter blow-up forces a genuine split between long
and short axes. The reciprocal powered ratio avoids fractional powers. -/
theorem proper_axis_split (l : ℕ → Fin d → ℝ) (hp : ∀ n i, 0 < l n i)
    (hm : ∀ n, Antitone (l n)) {t D : ℕ → ℝ} {A : ℝ} (ha : 0 < A)
    (ht : ∀ n, 0 < t n) (hd : ∀ n, 0 < D n) (hu : ∀ n, D n ≤ 2*d*l n 0)
    (hb : ∀ n, ∀ m > (0:ℝ), (∀ i, m ≤ l n i) → m^(d+1) ≤ A*t n)
    (hg : Tendsto (fun n => t n / D n ^ (d+1)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (r : Fin d → ℝ) (k : ℕ), StrictMono φ ∧ r 0 = 1 ∧ Antitone r ∧
      (∀ i, Tendsto (fun n => l (φ n) i / l (φ n) 0) atTop (𝓝 (r i))) ∧
      0 < k ∧ k < d ∧ (∀ i : Fin d, i.val < k → 0 < r i) ∧
      (∀ i : Fin d, k ≤ i.val → r i = 0) ∧
      ∀ i j : Fin d, i.val < k → k ≤ j.val →
        Tendsto (fun n => l (φ n) j / l (φ n) i) atTop (𝓝 0) := by
  obtain ⟨φ,r,hφ,h0,hr,hn,H⟩ := axis_subsequence l hp hm
  let z : Fin d := ⟨d-1,by have := NeZero.pos d; omega⟩
  have hz (n : ℕ) : (l n z / l n 0) ^ (d+1) ≤
      (A * (2*(d:ℝ))^(d+1)) * (t n / D n ^ (d+1)) := by
    have he := hb n (l n z) (hp n z) (fun i => hm n (show i.val ≤ d-1 by omega))
    have hi := pow_le_pow_left₀ (hd n).le (hu n) (d+1)
    rw [mul_pow] at hi
    rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (pow_pos (hp n 0) _) (pow_pos (hd n) _)]
    apply (mul_le_mul he hi (pow_pos (hd n) _).le (mul_pos ha (ht n)).le).trans
    exact le_of_eq (by ring)
  have hg' := (hg.comp hφ.tendsto_atTop).const_mul (A * (2*(d:ℝ))^(d+1))
  have hle := le_of_tendsto_of_tendsto ((H z).pow (d+1)) hg'
    (Eventually.of_forall fun n => hz (φ n))
  rw [mul_zero] at hle
  have he : r z = 0 := le_antisymm (le_of_not_gt fun h => (not_lt.mpr hle) (pow_pos h _)) (hn z)
  obtain ⟨k,hk,hkd,hl,hs⟩ := split_limiting_axes r h0 hr hn ⟨z,he⟩
  refine ⟨φ,r,k,hφ,h0,hr,H,hk,hkd,hl,hs,?_⟩
  intro i j hi hj
  have hh := (H j).div (H i) (hl i hi).ne'
  simpa only [Pi.div_def,hs j hj,zero_div,div_div_div_cancel_right₀ (hp _ _).ne'] using hh
end P21481
