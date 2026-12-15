module

public import BoltzmannBlowup.Fluid.LerayFlight.RadialWeight

/-!
# Uniform energy bounds on translated radial waves

In the acoustic argument for Remark 4 (`sec:conclude`), component
estimates for one profile also give estimates for all its outward
translations. Only the initial lower bound for the radius and the
width enter the constant.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Energy

/-- Common positive bound on the radial profile and its derivative. -/
structure Size (g : ℝ → ℝ) (M : ℝ) : Prop where
  /-- A strictly positive constant. -/
  pos : 0 < M
  /-- Bound on the profile. -/
  value : ∀ r, |g r| ≤ M
  /-- Bound on its radial derivative. -/
  derivative : ∀ r, |deriv g r| ≤ M

variable {a b c L M : ℝ} {g : ℝ → ℝ}

/-- Every fixed annular profile has a finite size. -/
theorem Annular.size (h : Annular a b g) : ∃ M : ℝ, Size g M := by
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuous h.smooth.continuous
  obtain ⟨D,hD⟩ := h.diff.compact.exists_bound_of_continuous h.diff.smooth.continuous
  refine ⟨max (max C D) 1,lt_max_of_lt_right zero_lt_one,fun r => ?_,fun r => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hC r).trans ((le_max_left _ _).trans (le_max_left _ _))
  · rw [← Real.norm_eq_abs]
    exact (hD r).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The scalar component vanishes off its radial shell. -/
theorem Annular.scalar_zero (h : Annular a b g) (k : ℝ) (y : Vel) :
    ∀ x ∉ band y a b, scalarWave k y g x = 0 := by
  intro x hx
  have hz := h.diff.vanish (show ‖x-y‖ ∉ Icc a b from hx)
  simp [scalarWave,hz]

/-- The vector components vanish off their radial shell. -/
theorem Annular.vector_zero (h : Annular a b g) (y : Vel) (i : Fin 3) :
    ∀ x ∉ band y a b, vectorWave y g i x = 0 := by
  intro x hx
  have hz := h.coefficient.vanish (show ‖x-y‖ ∉ Icc a b from hx)
  simp [vectorWave,hz]

/-- Uniform scalar energy on a shell of bounded width. -/
theorem Annular.scalar_bound (h : Annular a b g) (hm : Size g M) (hc : 0 < c)
    (hL : b-a ≤ L) (k : ℝ) (y : Vel) :
    SquareBound volume (scalarWave k y g) (waveCost c L k * M^2) := by
  refine wave_bound (h.scalar k y) h.pos h.order hL (h.scalar_zero k y) ?_
  intro x hx
  have hn := h.pos.trans_le hx.1
  simp only [scalarWave,Pi.smul_apply,smul_eq_mul,abs_mul,abs_div,abs_of_pos hn,
    mul_assoc,div_mul_cancel₀ _ hn.ne']
  exact mul_le_mul (by unfold factor; linarith only [inv_pos.mpr hc])
    (hm.derivative _) (abs_nonneg _) (by unfold factor; positivity)

/-- Uniform energy for each velocity component of a wave. -/
theorem Annular.vector_bound (h : Annular a b g) (hm : Size g M) (hc : 0 < c)
    (hca : c ≤ a) (hL : b-a ≤ L) (k : ℝ) (y : Vel) (i : Fin 3) :
    SquareBound volume (vectorWave y g i) (waveCost c L k * M^2) := by
  refine wave_bound (h.vector y i) h.pos h.order hL (h.vector_zero y i) ?_
  intro x hx
  let r := ‖x-y‖
  have hr : c ≤ r := hca.trans hx.1
  have hn := hc.trans_le hr
  have he : vectorWave y g i x * r =
      (deriv g r - g r / r) * ((x-y) i / r) := by
    change (deriv g r / r^2 - g r / r^3) * (x-y) i * r = _
    field_simp
  have hdir : |(x-y) i / r| ≤ 1 := by
    rw [abs_div,abs_of_pos hn,div_le_iff₀ hn,one_mul,← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x-y) i
  change |vectorWave y g i x| * r ≤ _
  rw [← abs_of_pos hn,← abs_mul,he,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) hdir).trans ?_
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos hn]
  have hd := (div_le_div_of_nonneg_right (hm.value r) hn.le).trans
    (div_le_div_of_nonneg_left hm.pos.le hc hr)
  refine (add_le_add (hm.derivative _) hd).trans ?_
  unfold factor
  rw [div_eq_mul_inv]
  linarith only [mul_nonneg (abs_nonneg k⁻¹) hm.pos.le]


end BoltzmannBlowup.Fluid.LerayFlight
