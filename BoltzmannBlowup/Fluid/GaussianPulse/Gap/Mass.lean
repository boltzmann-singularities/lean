module

public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Positive
public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Signed
public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Moment
public import BoltzmannBlowup.Fluid.GaussianPulse.Transport

/-!
# Lower bounds on single-shell Gaussian masses

§6.2, `eq:diff`. Integrating on a fixed ball of normalised velocities gives two
bounds. At the centre we retain half the correction. For spatial increments
we charge the uniform errors on that ball and keep the nonnegative frozen
drop, quantitatively on its matching shell.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Gap

open Pulse Lift Paired

variable {S : Packets} {n : ℕ} {d : ℝ}

/-- The full packet sample after the velocity change of variables. -/
def scaled (S : Packets) (d : ℝ) (n : ℕ) (s : ℝ) (y w : Vel) :=
  speed n ^ 3 * Density.sample S d n s y w

private theorem scaled_split (S : Packets) (d : ℝ) (n : ℕ) (s : ℝ) (y w : Vel) :
    scaled S d n s y w =
      signedSample S n s y w + sc n (-d) * kernel n (s * speed n) y w := by
  have hk := speed_pos n
  rw [scaled, Density.sample, profile, signedSample, kernel_eq, mul_add]
  congr 1
  field_simp

private theorem scaled_integrable (hn : (S.P n).K₀ ≤ speed n) (d s : ℝ) (y : Vel) :
    Integrable (scaled S d n s y) :=
  ((Density.sample_good hn d s).integrable y).const_mul _

private theorem scaled_integral (S : Packets) (d : ℝ) (n : ℕ) (s : ℝ) (y : Vel) :
    (∫ w, scaled S d n s y w) = massAt (profile S d n) s y := by
  rw [Density.mass_normalized, Pi.smul_apply, smul_eq_mul, Pulse.average, ← integral_const_mul]
  rfl

/-- For any density exponent in the range of positivity, the integral at the
centre is nonnegative, with a quantitative lower bound on short flights. -/
theorem mass_floor (hS : Slow S) (hd : d ≤ 1/128) :
    ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      0 ≤ massAt (profile S d n) s 0 ∧
      (0 ≤ s * speed n → s * speed n ≤ axialScale n →
        c * sc n (-d) ≤ massAt (profile S d n) s 0) := by
  obtain ⟨a,ha,hm⟩ := transverse_mass
  refine ⟨a * (floorValue / 2),mul_pos ha (half_pos floorValue_pos),?_⟩
  filter_upwards [lower hS hd, admissible S] with n hn hk s
  rw [← scaled_integral]
  have hg (w : Vel) : 0 ≤ scaled S d n s 0 w := by
    refine mul_nonneg (pow_nonneg (speed_pos n).le _) ?_
    exact (div_nonneg (positivePart_nonneg _ _ _) (by norm_num)).trans (hn _)
  refine ⟨integral_nonneg hg,fun hL hu => ?_⟩
  rw [mul_assoc]
  refine hm (scaled_integrable hk d s 0) hg (fun w hw => ?_)
  have hp := mul_le_mul_of_nonneg_left (hn (0 + s • (speed n • w),speed n • w))
    (pow_nonneg (speed_pos n).le 3)
  refine le_trans ?_ hp
  rw [kernel_eq]
  have hK := speed_pos n
  calc
    _ ≤ kernel n (s * speed n) 0 w / 2 * sc n (-d) :=
      mul_le_mul_of_nonneg_right (by gcongr; exact center_floor hL hu hw) (sc_nonneg _ _)
    _ = _ := by field_simp

/-- Cost of the variations integrated over the normalised velocity ball. -/
def budget : ℝ := volume.real (Metric.closedBall (0:Vel) 4) * 36

private def cost (n : ℕ) (x : Vel) : Vel → ℝ :=
  (Metric.closedBall 0 4).indicator (fun _ => 36 * modulus ‖x‖ * freezeRate n)

private theorem cost_integrable (n : ℕ) (x : Vel) : Integrable (cost n x) :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)

private theorem cost_integral (n : ℕ) (x : Vel) :
    (∫ w, cost n x w) = budget * modulus ‖x‖ * freezeRate n := by
  rw [cost, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, budget]
  ring

private theorem corrected (h : Signed.Allowance (S.P n) (speed n) (sc n (1/256)))
    (s : ℝ) (x w : Vel) :
    sc n (-(exponent true)) * drop n (s * speed n) (sc n 1 • x) w ≤
      scaled S (exponent true) n s 0 w - scaled S (exponent true) n s (sc n 1 • x) w +
        cost n x w := by
  by_cases hw : w ∈ Metric.closedBall (0:Vel) 4
  · rw [scaled_split, scaled_split, cost, indicator_of_mem hw]
    have hu := (neg_le_abs _).trans (signed_variation h s x w)
    linarith only [positive_variation n (s * speed n) x w,hu]
  have ht : ¬ ‖w‖ ≤ 4 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
  have hz (y : Vel) : scaled S (exponent true) n s y w = 0 := by
    rw [scaled, show Density.sample S (exponent true) n s y w = 0 from by
      by_contra hc
      exact ht ((Density.sample_good h.threshold _ _).bound y w hc), mul_zero]
  have hx : ζ ‖w‖ = 0 := by
    by_contra hc
    exact ht ((ζ_range (norm_nonneg w) hc).2.le.trans (by norm_num))
  rw [hz, hz, cost, indicator_of_notMem hw, drop, hx]
  simp

/-- The signed plus positive mass drop, charged with the summable error. -/
def adjusted (S : Packets) (n : ℕ) (s : ℝ) (x : Vel) : ℝ :=
  massAt (profile S (exponent true) n) s 0 -
      massAt (profile S (exponent true) n) s (sc n 1 • x) +
    budget * modulus ‖x‖ * freezeRate n

/-- The charged single-shell difference never decreases the lower bound,
and contributes quantitatively for short flights and separated test points. -/
theorem adjusted_floor (hS : Slow S) :
    ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ (s : ℝ) (x : Vel), 0 ≤ adjusted S n s x ∧
      (0 ≤ s * speed n → s * speed n ≤ axialScale n → Apart (sc n 1 • x) →
        c * sc n (-(exponent true)) ≤ adjusted S n s x) := by
  obtain ⟨a,ha,hm⟩ := transverse_mass
  refine ⟨a * (floorValue / 82),mul_pos ha (div_pos floorValue_pos (by norm_num)),?_⟩
  filter_upwards [Signed.eventually_allowance hS (show (0:ℝ) < 1/256 by norm_num)]
    with n hn s x
  let f := scaled S (exponent true) n s
  let g := fun w => f 0 w - f (sc n 1 • x) w
  have hi (y : Vel) : Integrable (f y) := scaled_integrable hn.threshold _ _ _
  have hg : Integrable g := (hi _).sub (hi _)
  have he : adjusted S n s x = ∫ w, g w + cost n x w := by
    rw [integral_add hg (cost_integrable n x),cost_integral]
    unfold g f
    rw [integral_sub (hi _) (hi _), scaled_integral, scaled_integral, adjusted]
  rw [he]
  have hu (w : Vel) : 0 ≤ g w + cost n x w :=
    (mul_nonneg (sc_nonneg _ _) (drop_nonneg _ _ _ _)).trans (corrected hn s x w)
  refine ⟨integral_nonneg hu,fun hL hB hx => ?_⟩
  rw [mul_assoc,mul_comm (floorValue / 82)]
  exact hm (hg.add (cost_integrable n x)) hu (fun w hw =>
    (mul_le_mul_of_nonneg_left (drop_floor hL hB hx hw) (sc_nonneg _ _)).trans
      (corrected hn s x w))

end BoltzmannBlowup.Fluid.GaussianPulse.Gap
