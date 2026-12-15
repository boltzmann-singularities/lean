module

public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Profile
public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Factors

/-!
# Returning moving-frame estimates to physical variables

The shell estimate relative to the narrow weight (`eq:data`) is
unchanged by a fixed number of commuting differentiations. We use
the physical velocity range and $rBV^b\le1$ after choosing the
initial index independently of every derivative order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Joint

open Pulse Lift
open BoltzmannBlowup.Fluid.Classical (Motion)

variable {ε T d M : ℝ} {n : ℕ} {v : Vel}

/-- Relative exponent of a shell in the narrow weight. -/
def exponent (d : ℝ) : ℝ := -d + (1 + speedPower) * (decayP - 3)

/-- Both alternatives of (3.4) give a strictly negative relative exponent. -/
theorem exponent_neg (hd : -(1:ℝ)/256 ≤ d) : exponent d < 0 := by
  unfold exponent speedPower decayP
  linarith

/-- Coefficient from the velocity rescaling and the upper end of the annulus. -/
def coefficient (ε : ℝ) : ℝ := (ε^3)⁻¹ * (1 + 4*ε)^decayP

/-- Positivity for positive kinetic parameters. -/
theorem coefficient_pos (hε : 0 < ε) : 0 < coefficient ε := by unfold coefficient; positivity

private theorem amplitude (d : ℝ) (hε : 0 < ε) (h : ‖v‖ ≤ 4 * velocity ε n) :
    (radius n / ε)^3 * (sc n (-d) * (speed n ^ 3)⁻¹) ≤
      coefficient ε * sc n (exponent d) * bracket v ^ (-decayP) := by
  have hv := bracket_pos v
  have hs := speed_pos n
  have hr := radius_pos n
  have hd := sc_pos n (-d)
  rw [Real.rpow_neg hv.le, ← div_eq_mul_inv _ (bracket v ^ decayP), le_div_iff₀ (by positivity)]
  have hb := Real.rpow_le_rpow hv.le (Data.bracket_upper h) (by norm_num [decayP] : 0 ≤ decayP)
  refine (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ (radius n / ε)^3 * (sc n (-d) * (speed n ^ 3)⁻¹))).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (sc_nonneg _ _), coefficient, radius, speed, div_pow,
    div_eq_mul_inv, sc_pow, sc_pow, sc_inv, sc_rpow]
  have he : sc n (-1 * ((3:ℕ):ℝ)) * (sc n (-d) * sc n (-(speedPower*((3:ℕ):ℝ)))) *
      sc n ((1+speedPower)*decayP) = sc n (exponent d) := by
    rw [sc_mul n (-d), sc_mul, sc_mul]
    congr 1
    unfold exponent
    push_cast
    ring
  rw [← he]
  ring

/-- Return from the packet envelope to the narrow profile in phase variables. -/
theorem envelope_narrow (hε : 0 < ε) (hw : radius n * axialScale n * bracket v ^ transportB ≤ 1)
    (h : ‖v‖ ≤ 4 * velocity ε n) (x : Vel) (T d : ℝ) :
    (radius n / ε)^3 * Jets.envelope d n (chart ε T n 0 x v) ≤
      coefficient ε * sc n (exponent d) * narrow ε T decayP 0 x v := by
  have hs := (Jets.shape_le n (chart ε T n 0 x v)).trans (Data.shape_narrow hw x ε T 0)
  have hc := coefficient_pos hε
  have ha := sc_pos n (exponent d)
  have hv := bracket_pos v
  rw [Jets.envelope,← mul_assoc,narrow,← mul_assoc (coefficient ε * sc n (exponent d))]
  exact mul_le_mul (amplitude d hε h) hs (by unfold shape; positivity) (by positivity)

/-- Every shell derivative in the actual moving frame has a geometric
majorant. Its exponent and the admissibility conditions are independent
of the order and of the choice of frame. -/
theorem shell_bound (S : Packets) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128)
    (m : ℕ) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ n, (S.P n).K₀ ≤ speed n →
      (∀ v : Vel, ‖v‖ ≤ 4 * velocity ε n →
        radius n * axialScale n * bracket v ^ transportB ≤ 1) →
      ∀ x v, Jets.Bound m (Pulse.transform ε T (shell ε T S d n) x v ∘ a.coordinates)
        (C * sc n (exponent d) * narrow ε T decayP 0 x v) := by
  obtain ⟨C,hC,h⟩ := packet_bound S hd ε m hM
  have hc := coefficient_pos hε
  refine ⟨C * coefficient ε, by positivity, fun {a} ht n hn hw x v => ?_⟩
  let p := chart ε T n 0 x v
  have hr := radius_pos n
  have he : Pulse.transform ε T (shell ε T S d n) x v ∘ a.coordinates =
      fun q => (radius n / ε)^3 * (profile S d n ∘ move ε n p a) q := by
    funext q
    rw [Function.comp_apply,Pulse.transform,shell,move_chart]
    rfl
  rw [he]
  by_cases hs : speed n/2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 4 * speed n
  · have hv : ‖v‖ ≤ 4 * velocity ε n := by
      have hu : ‖(radius n / ε) • v‖ ≤ 4 * speed n := hs.2
      rw [norm_smul_of_nonneg (by positivity)] at hu
      rw [velocity_eq]
      field_simp at hu ⊢
      linarith only [hu]
    refine ((h ht n hn p).scale (by positivity : 0 ≤ (radius n / ε)^3)).mono ?_
    have h₁ := Jets.envelope_pos d n p
    have h₂ : Real.exp (-‖radius n • p.1‖^2/2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    have h₃ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le h₂) h₁.le)
      (by positivity : 0 ≤ (radius n / ε)^3)
    refine h₃.trans ?_
    rw [mul_left_comm, mul_assoc (C * coefficient ε), mul_assoc C, ← mul_assoc (coefficient ε)]
    exact mul_le_mul_of_nonneg_left (envelope_narrow hε (hw v hv) hv x T d) hC.le
  have h₁ := sc_pos n (exponent d)
  have h₂ := Gain.narrow_pos ε T decayP 0 x v
  refine Jets.Bound.zero ?_ (by positivity)
  filter_upwards [outside hn hs ε d a] with q hq
  rw [hq]
  exact mul_zero _

end BoltzmannBlowup.Fluid.GaussianPulse.Joint
