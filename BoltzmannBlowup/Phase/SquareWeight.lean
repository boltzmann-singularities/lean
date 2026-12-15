module

public import BoltzmannBlowup.Phase.Square
public import BoltzmannBlowup.Characteristics.InstantGain
public import BoltzmannBlowup.Conservation.Transport

/-!
# An integrable majorant for the pair weight in §2.5

Retaining both velocity tails in (2.7), `eq:product`, leaves a factor
of at least `V⁻²` even at the ceiling of the Sobolev exponent. After
squaring and translating the position variable, the resulting majorant
is a product of two integrable functions.

Main declarations `phaseMajorant_nonneg`, `phaseMajorant_square_integrable` and
`squareBound_of_decay`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Regular

/-- The square of this common majorant is integrable over phase space. -/
def phaseMajorant (z : Phase) : ℝ :=
  Real.exp (-(‖z.1 + z.2‖ ^ 2) / 8) * (1 / bracket z.2 ^ 2)

/-- Positivity of the common majorant. -/
theorem phaseMajorant_nonneg (z : Phase) : 0 ≤ phaseMajorant z :=
  mul_nonneg (Real.exp_pos _).le (by positivity)

/-- Joint integrability of the squared majorant follows by the shear
`(x,v) ↦ (x+v,v)` and the integrable fourth-order velocity tail. -/
theorem phaseMajorant_square_integrable :
    Integrable (fun z => phaseMajorant z ^ 2) (volume.prod volume) := by
  have h := integrable_focusing_gaussian (show (1 : ℝ) / 2 < 1 by norm_num)
  have hi := (measurePreserving_flight_shear 1).integrable_comp_of_integrable
    (h.mul_prod fourth_tail_integrable)
  refine hi.congr (Eventually.of_forall fun z => ?_)
  change Real.exp (-(‖(1 - (1 : ℝ) / 2) • (z.1 + (1 : ℝ) • z.2)‖ ^ 2)) *
    (1 / bracket z.2 ^ 4) = phaseMajorant z ^ 2
  rw [one_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1/2),
    mul_pow, phaseMajorant, mul_pow, ← Real.exp_nat_mul, div_pow,
    one_pow, ← pow_mul, show 2 * 2 = (4 : ℕ) by norm_num]
  congr 2
  push_cast
  ring

/-- The two available decay exponents both dominate the common
square-integrable majorant after taking the velocity reciprocal. -/
theorem squareBound_of_decay {F : Field} {S : Set ℝ} {j : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ S, ∀ l : List Phase, l.length = j → (∀ h ∈ l, ‖h‖ ≤ 1) → ∀ z,
      |diff (F t) l z| ≤ C * (l.map norm).prod *
        (1 / bracket z.2 ^ (if j = 0 then 6 else 2 : ℕ)) *
        Real.exp (-(‖z.1 + z.2‖ ^ 2) / 8)) :
    SquareBound F S j := by
  refine ⟨fun z => C ^ 2 * phaseMajorant z ^ 2, phaseMajorant_square_integrable.const_mul _,
    fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  intro t ht e he h hh h1 z
  have hn : ‖h • e‖ ≤ h := by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    exact mul_le_of_le_one_right hh.le he
  let l := List.replicate j (h • e)
  have hl (v : Phase) (hv : v ∈ l) : ‖v‖ ≤ 1 := by
    rw [List.eq_of_mem_replicate hv]
    exact hn.trans h1
  have hu := hb t ht l (List.length_replicate ..) hl z
  simp only [l, List.map_replicate, List.prod_replicate] at hu
  have hv : 1 ≤ bracket z.2 := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have ht' : 1 / bracket z.2 ^ (if j = 0 then 6 else 2 : ℕ) ≤ 1 / bracket z.2 ^ 2 :=
    one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hv) _)
      (pow_le_pow_right₀ hv (by split <;> norm_num))
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn j) hC)
    ht' (by have := zero_lt_one.trans_le hv; positivity) (by positivity)
  have hfin := hu.trans (mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le)
  refine (pow_le_pow_left₀ (abs_nonneg _) hfin 2).trans_eq ?_
  rw [mul_comm (2 : ℕ) j, pow_mul]
  unfold phaseMajorant
  ring

end BoltzmannBlowup.Regular
