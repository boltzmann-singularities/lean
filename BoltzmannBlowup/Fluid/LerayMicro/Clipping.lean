module

public import BoltzmannBlowup.Fluid.LerayMicro.Parameters

/-!
# Truncation at a fixed ratio to the Maxwellian

For Remark 4 (`sec:conclude`), a velocity weight need not be bounded
on the whole space. Uniform weighted estimates remain available on
the part of the density truncated at a fixed ratio to equilibrium.
The soft indicator `amplitude` will detect departures from equilibrium.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

/-- Squared fluctuation capped at the equilibrium scale. -/
def clipped (ε : ℝ) (H : Gas) (p : ST × Vel) :=
  min (field H p ^ 2) (M p.2 / ε^2)

/-- A bounded coefficient equal to one at relative changes of order one. -/
def amplitude (ε : ℝ) (H : Gas) (p : ST × Vel) :=
  min 1 (ε^2 * field H p ^ 2 / M p.2)

/-- Polynomial factor of the common envelope of the five modes. -/
def shape (v : Vel) := ∑ i : Fin 5, Spectral.mode i v ^ 2

/-- The polynomial factor has temperate growth. -/
theorem shape_growth : Function.HasTemperateGrowth shape := by
  have hm (i : Fin 5) : Function.HasTemperateGrowth (Spectral.mode i) := by
    fin_cases i
    · exact Function.HasTemperateGrowth.const _
    · exact Expansion.temperate_coord 0
    · exact Expansion.temperate_coord 1
    · exact Expansion.temperate_coord 2
    · exact Spectral.temperate_heat
  exact Function.HasTemperateGrowth.sum fun i _ => (hm i).pow 2

/-- The envelope factors through a single copy of the Maxwellian. -/
theorem modes_eq (v : Vel) : modes v = shape v * M v := by
  simp only [modes,shape,Spectral.basis_eq,mul_pow,sqrtM_sq,Finset.sum_mul]

/-- Positivity of the capped energy. -/
theorem clipped_nonneg (ε : ℝ) (H : Gas) (p : ST × Vel) : 0 ≤ clipped ε H p :=
  le_min (sq_nonneg _) (div_nonneg (M_pos _).le (sq_nonneg _))

/-- The energy cutoff is pointwise dominated by the original square. -/
theorem clipped_le (ε : ℝ) (H : Gas) (p : ST × Vel) :
    clipped ε H p ≤ field H p ^ 2 := min_le_left ..

/-- The coefficient detecting large deviations lies in the unit interval. -/
theorem amplitude_mem (ε : ℝ) (H : Gas) (p : ST × Vel) :
    amplitude ε H p ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (M_pos _).le),
    min_le_left ..⟩

/-- Multiplying the bounded amplitude by equilibrium restores the small factor ε². -/
theorem amplitude_scaled (ε : ℝ) (H : Gas) (p : ST × Vel) :
    M p.2 * amplitude ε H p ≤ ε^2 * field H p ^ 2 :=
  (le_div_iff₀' (M_pos _)).mp (min_le_right ..)

/-- The capped energy as a multiple of the Maxwellian. -/
theorem clipped_eq {ε : ℝ} (hε : 0 < ε) (H : Gas) (p : ST × Vel) :
    clipped ε H p = M p.2 / ε^2 * amplitude ε H p := by
  rw [clipped,amplitude,mul_min_of_nonneg _ _ (div_nonneg (M_pos _).le (sq_nonneg _)),
    mul_one,min_comm]
  have hp := M_pos p.2
  congr 1
  field_simp

/-- A scalar truncation estimate separating a reference value and
the deviation from it. -/
theorem cap_scalar (a b L : ℝ) (hL : 0 ≤ L) :
    min (a^2) (L^2) ≤ b^2 + 2 * |a-b| * L := by
  let u := min |a| L
  have hu : 0 ≤ u := le_min (abs_nonneg _) hL
  have ha : u ≤ |b| + |a-b| := (min_le_left ..).trans (by
    simpa only [sub_add_cancel,add_comm (|a-b|)] using abs_add_le (a-b) b)
  have hb : u * u ≤ u * |b| + L * |a-b| := by
    refine (mul_le_mul_of_nonneg_left ha hu).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_right ..) (abs_nonneg _))
  have he : min (a^2) (L^2) ≤ u^2 := by
    rcases le_total |a| L with h | h
    · simpa only [u,min_eq_left h,sq_abs] using (min_le_left (a^2) (L^2))
    · rw [show u = L from min_eq_right h]
      exact min_le_right ..
  linarith only [he,hb,sq_nonneg (u-|b|),sq_abs b]

/-- Weighted Young estimate leaving the same local denominator as
in the scaled microscopic energy. -/
theorem cross_scalar {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (w b : ℝ) (v : Vel) :
    w * (2 * |b| * (sqrtM v / ε)) ≤
      (1+D) * (w^2 * M v) + b^2 / (ε^2 * (1+D)) := by
  have hd : 0 < 1+D := by positivity
  rw [← sqrtM_sq v,← sq_abs b]
  field_simp
  linarith only [sq_nonneg (|b| - ε * (1+D) * w * sqrtM v)]

/-- Velocity factor used to bound the regular part of a weighted truncation. -/
def weightedShape (W : Vel → ℝ) (v : Vel) := (2 * W v ^ 2 + shape v ^ 2) * M v

/-- The regular factor is integrable under a single weighted L² condition. -/
theorem weightedShape_int {W : Vel → ℝ} (hw : Integrable (fun v => W v ^ 2 * M v)) :
    Integrable (weightedShape W) := by
  have hi := integrable_mul_M (shape_growth.pow 2)
  unfold weightedShape
  simp only [add_mul,mul_assoc]
  exact (hw.const_mul 2).add hi

/-- Scaled microscopic part divided by one plus the local energy. -/
def scaled (ε : ℝ) (H : Gas) (p : ST × Vel) :=
  field (residual H) p ^ 2 / (ε^2 * (1 + density H p.1))

/-- A pointwise velocity weight is allowed on the capped square. The
full cost of the weight only appears against a Gaussian. -/
theorem clipped_bound {H : Gas} {p : ST × Vel} {ε : ℝ} (hε : 0 < ε)
    (hh : MemLp (H p.1.1 p.1.2) 2 volume) {W : Vel → ℝ} (hw : 0 ≤ W p.2) :
    W p.2 * clipped ε H p ≤ (1 + density H p.1) * weightedShape W p.2 + scaled ε H p := by
  let b := Spectral.P (H p.1.1 p.1.2) p.2
  have he := cap_scalar (field H p) b (sqrtM p.2 / ε)
    (div_nonneg (sqrtM_pos _).le hε.le)
  rw [div_pow,sqrtM_sq] at he
  refine (mul_le_mul_of_nonneg_left he hw).trans ?_
  rw [mul_add]
  have hd := density_nonneg H p.1
  have hb : b ^ 2 ≤ density H p.1 * modes p.2 := Spectral.P_pointwise hh p.2
  rw [modes_eq] at hb
  have hj : W p.2 * shape p.2 ≤ W p.2 ^ 2 + shape p.2 ^ 2 := by
    nlinarith only [sq_nonneg (W p.2 - shape p.2),sq_nonneg (W p.2),sq_nonneg (shape p.2)]
  have hl := mul_le_mul_of_nonneg_right hj (mul_nonneg hd (M_pos p.2).le)
  have hm := mul_le_mul_of_nonneg_right (add_nonneg (sq_nonneg (W p.2))
    (sq_nonneg (shape p.2))) (M_pos p.2).le
  have hx := cross_scalar hd hε (W p.2) (field H p - b) p.2
  change W p.2 * b ^ 2 + W p.2 * (2 * |field H p-b| * (sqrtM p.2 / ε)) ≤
    (1+density H p.1) * weightedShape W p.2 +
      (field H p - b) ^ 2 / (ε^2*(1+density H p.1))
  unfold weightedShape
  linarith only [mul_le_mul_of_nonneg_left hb hw,hl,hm,hx]

end BoltzmannBlowup.Fluid.LerayMicro
