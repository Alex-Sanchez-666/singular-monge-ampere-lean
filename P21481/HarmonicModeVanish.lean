import P21481.EulerVanish
import P21481.EulerRoots
namespace P21481

/-- The radial equation for a spherical harmonic coefficient of degree j,
after multiplication by the dimension times the square of the radius. -/
theorem harmonic_mode_vanish {d : ℕ} (hd : 1 < d) (j : ℕ)
    {f g h : ℝ → ℝ} {C : ℝ}
    (hf : ∀ r > 0, HasDerivAt f (g r) r)
    (hg : ∀ r > 0, HasDerivAt g (h r) r)
    (he : ∀ r > 0, (d:ℝ)*r^2*h r + (d-1:ℝ)*r*g r - (j:ℝ)*(j+(d:ℝ)-2)*f r = 0)
    (hc : ∀ r > 0, |f r| ≤ C*r^(1+(d:ℝ)⁻¹)) : ∀ r > 0, f r = 0 := by
  obtain ⟨a,b,hab,hs,hp,ha,hb⟩ := euler_roots hd j
  refine euler_vanish hab ha hb hf hg ?_ hc
  intro r hr
  rw [show 1-a-b = 1-(d:ℝ)⁻¹ by linarith,hp]
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  field_simp
  linarith [he r hr]

end P21481
