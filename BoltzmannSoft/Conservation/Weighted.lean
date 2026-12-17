module

public import BoltzmannSoft.Conservation.Transport
public import BoltzmannSoft.Data.Entropy

/-!
# The velocity weight in the conservation law

For (1.1), `eq:be`, conservation of mass and kinetic energy also gives
the equality of integrals weighted by V². The comparison in §2.3
itself uses only the mass law.

Main declaration `Conserved.weighted`.
-/

@[expose] public section

open MeasureTheory

namespace BoltzmannSoft

/-- Equality of the `V²`-weighted integrals follows from conservation of
mass and kinetic energy. -/
theorem Conserved.weighted {k : Kernel} {d t : ℝ} {f : Gas}
    (h : Conserved k d f t) (hd : 0 < d) :
    Integrable (fun z : Vel × Vel => bracket z.2 ^ 2 * f t z.1 z.2)
      (volume.prod volume) ∧
    (∫ z : Vel × Vel, bracket z.2 ^ 2 * f t z.1 z.2 ∂volume.prod volume) =
    ∫ z : Vel × Vel, bracket z.2 ^ 2 * datum k d z.1 z.2 ∂volume.prod volume := by
  obtain ⟨⟨hm, he⟩, -, ⟨hn, hf⟩⟩ := h
  obtain ⟨hi, hj, -⟩ := initial_integrals k hd
  simp only [one_mul] at hm he
  simp only [bracket_sq, add_mul, one_mul]
  refine ⟨hm.add hn, ?_⟩
  rw [integral_add hm hn, integral_add hi hj, he, hf]

end BoltzmannSoft
