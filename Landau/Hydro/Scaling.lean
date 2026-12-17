module

public import Landau.Hydro.Fields
public import Landau.Hydro.Scale
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Ring

/-!
# Change of velocity variables

In §4.2, equation (1.4) (`eq:hydro`), the Jacobian `M³` combines
with the normalising factor `M² L(M)^(3/4) / ε`. Here we verify the
exact changes of variables for mass, vector momentum and centred
temperature. `fields_rescaled` then identifies the three normalised
quantities with the fields of one rescaled distribution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Landau.Hydro

private theorem integral_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Vel → E) {m : ℝ} (hm : 0 < m) :
    (∫ z : Vel, g (m • z)) = (m ^ 3)⁻¹ • ∫ v, g v := by
  simpa only [show Module.finrank ℝ Vel = 3 by simp [Vel]] using
    Measure.integral_comp_smul_of_nonneg volume g m (hR := hm.le)

/-- Density rescales by the amplitude divided by the Jacobian. -/
theorem rho_dilate (a : ℝ) {m : ℝ} (hm : 0 < m) (g : Vel → ℝ) :
    rho (dilate a m g) = a * (m ^ 3)⁻¹ * rho g := by
  unfold rho dilate
  rw [integral_const_mul, integral_scale g hm, smul_eq_mul, mul_assoc]

/-- The momentum gains an extra factor of inverse velocity. -/
theorem momentum_dilate (a : ℝ) {m : ℝ} (hm : 0 < m) (g : Vel → ℝ) :
    momentum (dilate a m g) = (a * (m ^ 3)⁻¹ * m⁻¹) • momentum g := by
  have he : (fun z => dilate a m g z • z) =
      fun z => (a * m⁻¹) • (g (m • z) • (m • z)) := by
    funext z
    rw [dilate, smul_smul, smul_smul]
    congr 1
    field_simp
  rw [momentum, he, integral_smul, integral_scale (fun v => g v • v) hm,
    smul_smul, momentum]
  congr 1
  ring

/-- The normalised bulk velocity is independent of the amplitude. -/
theorem bulk_dilate {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (g : Vel → ℝ) :
    bulk (dilate a m g) = m⁻¹ • bulk g := by
  rw [bulk, rho_dilate a hm, momentum_dilate a hm, bulk, smul_smul, smul_smul,
    mul_inv]
  congr 1
  field_simp

/-- The centred temperature scales quadratically in velocity. -/
theorem theta_dilate {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (g : Vel → ℝ) :
    theta (dilate a m g) = theta g / m ^ 2 := by
  have he : (fun z => ‖z - m⁻¹ • bulk g‖ ^ 2 * dilate a m g z) =
      fun z => (a / m ^ 2) * (‖m • z - bulk g‖ ^ 2 * g (m • z)) := by
    funext z
    rw [show z - m⁻¹ • bulk g = m⁻¹ • (m • z - bulk g) by
      rw [smul_sub, inv_smul_smul₀ hm.ne'], norm_smul, Real.norm_of_nonneg (inv_pos.mpr hm).le,
      dilate]
    field_simp
  rw [theta, bulk_dilate ha hm, he, integral_const_mul,
    integral_scale (fun v => ‖v - bulk g‖ ^ 2 * g v) hm, smul_eq_mul, rho_dilate a hm,
    show 3 * (a * (m ^ 3)⁻¹ * rho g) = a * (m ^ 3)⁻¹ * (3 * rho g) by ring,
    mul_inv, theta]
  field_simp

/-- The normalising factor in §4.2 is positive. -/
theorem factor_pos {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m) : 0 < factor ε m := by
  have := L_pos hm.le
  unfold factor
  positivity

/-- All three normalisations in (1.4) come from one change of variables. -/
theorem fields_rescaled {ε : ℝ} (hε : 0 < ε) (f : Gas) (b : Vel) (t : ℝ) :
    (rho (rescaled ε f b t), bulk (rescaled ε f b t), theta (rescaled ε f b t)) =
      let m := M (1 - t)
      let g := f t (ell (1 - t) • b)
      (rho g / (ε * m * L m ^ (-(3 / 4 : ℝ))), m⁻¹ • bulk g, theta g / m ^ 2) := by
  have hm := M_pos (1 - t)
  have hL := L_pos hm.le
  have ha := factor_pos hε hm
  dsimp only [rescaled]
  rw [rho_dilate _ hm, bulk_dilate ha hm, theta_dilate ha hm, Real.rpow_neg hL.le]
  congr 1
  unfold factor
  field_simp

end Landau.Hydro
