module

public import BoltzmannBlowup.Fluid.Pulse.Kernels
public import BoltzmannBlowup.Fluid.Pulse.Cell
public import BoltzmannBlowup.Fluid.Space.Dilation

/-!
# Exact moment identities of a single incoming shell

After the change of variables $v=(εK/r)w$ in `eq:pulse`, the transported
density is the average of `combined`. In the current the uncut signed
part is exactly the prescribed packet of `eq:lift`. The remaining
two terms are the cutoff error and the positive correction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε d : ℝ} {S : Packets} {n : ℕ}

/-- Phase coordinates on a scaled velocity ray. -/
theorem chart_flight (hε : 0 < ε) (T : ℝ) (n : ℕ) (t : ℝ) (x w : Vel) :
    chart ε T n t x (velScale ε n • w) =
      flight n (displacement T t n) (sc n 1 • x) w := by
  rw [chart_velocity hε, flight, displacement_eq]

/-- The scalar Jacobian of the velocity substitution cancels the prefactor. -/
theorem rho_cell (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ) (n : ℕ)
    (t : ℝ) (x : Vel) :
    rho (cell ε T S d n) t x =
      average (combined S d n (displacement T t n)) (sc n 1 • x) := by
  have hv := velScale_pos hε n
  rw [rho, mass, integral_scale_back hv]
  simp only [cell, chart_flight hε, integral_const_mul, smul_eq_mul]
  rw [mul_inv_cancel_left₀ (by positivity : velScale ε n ^ 3 ≠ 0)]
  rfl

/-- Smoothness in position of the density from one shell. -/
theorem Ready.rho_cell_smooth (hn : Ready S n) (hε : 0 < ε) (T d t : ℝ) :
    ContDiff ℝ ∞ (rho (cell ε T S d n) t) := by
  have he : rho (cell ε T S d n) t =
      fun x => average (combined S d n (displacement T t n)) (sc n 1 • x) :=
    funext (rho_cell hε _ _ _ _ _)
  rw [he]
  exact (hn.combined_sample _ _).average_smooth.comp (contDiff_const_smul _)

/-- Normalisation of the current before splitting its components. -/
theorem current_cell (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ) (n : ℕ) (t : ℝ) :
    current ε (cell ε T S d n) t =
      rescale (sc n 1) (sc n κ • average (weighted (combined S d n (displacement T t n)))) := by
  have hv := velScale_pos hε n
  funext x
  let f := combined S d n (displacement T t n)
  have he (w : Vel) :
      cell ε T S d n t x (velScale ε n • w) • (velScale ε n • w) =
        (velScale ε n ^ 3)⁻¹ • velScale ε n • weighted f (sc n 1 • x) w := by
    rw [cell, chart_flight hε, mul_smul, smul_comm _ (velScale ε n)]
    rfl
  rw [current, integral_scale_back hv]
  simp only [he, integral_smul]
  rw [smul_inv_smul₀ (by positivity : velScale ε n ^ 3 ≠ 0), ← mul_smul,
    velScale, inv_mul_cancel_left₀ hε.ne', ← sc_mul, mul_smul]
  rfl

/-- The cube of the geometric velocity scale is another geometric factor. -/
theorem speed_cube (n : ℕ) : sc n κ ^ 3 = sc n (3*κ) := by
  rw [sc_pow, mul_comm]
  norm_num

/-- The right inverse identity in normalised velocity coordinates. -/
theorem Ready.raw_current (hn : Ready S n) (s : ℝ) :
    sc n κ • average (weighted (raw S n (s * sc n κ))) = (S.P n).U s := by
  funext y
  rw [← (S.P n).J_eq _ hn.speed s y, integral_scale_back (sc_pos n κ)]
  rw [Pi.smul_apply, average, ← integral_smul, ← integral_smul, speed_cube]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  simp only [weighted, raw, signed, flight, smul_smul]
  congr 1
  ring

/-- The current error caused by the spatial cutoff. -/
def cutoffCurrent (S : Packets) (n : ℕ) (L : ℝ) : Vel → Vel :=
  sc n κ • average (weighted (residual S n L))

/-- The current of the positive correction in packet coordinates. -/
def positiveCurrent (d : ℝ) (n : ℕ) (L : ℝ) : Vel → Vel :=
  sc n (κ-d) • average (weighted (mask n L))

private theorem average_split (hn : Ready S n) (d L : ℝ) (y : Vel) :
    average (weighted (combined S d n L)) y =
      average (weighted (raw S n L)) y + average (weighted (residual S n L)) y +
      sc n (-d) • average (weighted (mask n L)) y := by
  have he (w : Vel) : weighted (combined S d n L) y w =
      weighted (raw S n L) y w + weighted (residual S n L) y w +
        sc n (-d) • weighted (mask n L) y w := by
    simp only [weighted, combined_eq, residual, add_smul, sub_smul, mul_smul]
    abel
  have hr := (hn.raw_sample L).weighted_sample.integrable y
  have hs := (hn.residual_sample L).weighted_sample.integrable y
  have hm := (mask_sample n L).weighted_sample.integrable y
  unfold average
  simp_rw [he]
  have ha : Integrable (fun w => weighted (raw S n L) y w +
      weighted (residual S n L) y w) := hr.add hs
  have hb : Integrable (fun w => sc n (-d) • weighted (mask n L) y w) := hm.smul (sc n (-d))
  rw [integral_add ha hb, integral_add hr hs, integral_smul]

/-- The exact three-term decomposition used for `eq:free`. -/
theorem Ready.current_split (hn : Ready S n) (hε : 0 < ε) (T d t : ℝ) :
    current ε (cell ε T S d n) t =
      rescale (sc n 1) ((S.P n).U (clock T t n) + cutoffCurrent S n (displacement T t n) +
        positiveCurrent d n (displacement T t n)) := by
  rw [current_cell hε, ← hn.raw_current]
  congr 1
  funext y
  simp only [cutoffCurrent, positiveCurrent, Pi.smul_apply, Pi.add_apply, average_split hn,
    smul_add, smul_smul, sc_mul, sub_eq_add_neg, displacement]

end BoltzmannBlowup.Fluid.Pulse
