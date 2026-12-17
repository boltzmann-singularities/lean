module

public import Landau.Hydro.Moments

/-!
# Positivity of the physical density and temperature

Theorem 1 (`theo:main`), §4.2. A strictly positive velocity slice with
finite moments through order two always has positive mass and positive
centred thermal energy. This applies at every pre-focusing point.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau.FiniteVelocityMoments

private theorem positive_integral {f : Vel → ℝ} (hi : Integrable f)
    (hp : ∀ᵐ v, 0 < f v) : 0 < ∫ v, f v := by
  have hn : 0 ≤ᵐ[volume] f := hp.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  obtain ⟨v, hv, hv'⟩ := (hp.and hz).exists
  exact hv.ne' hv'

/-- Positive velocity distributions have strictly positive density and
temperature whenever the first three raw moments exist absolutely. -/
theorem fields_pos {g : Vel → ℝ} (h : FiniteVelocityMoments g) (hp : ∀ v, 0 < g v) :
    0 < rho g ∧ 0 < theta g := by
  have hm : 0 < rho g := positive_integral h.mass (.of_forall hp)
  refine ⟨hm, mul_pos (inv_pos.mpr (mul_pos (by norm_num) hm))
    (positive_integral (h.centered _) ?_)⟩
  have ha : ∀ᵐ v : Vel, v ≠ bulk g := by simp [ae_iff]
  exact ha.mono fun v hv => mul_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)) 2) (hp v)

end Landau.FiniteVelocityMoments
