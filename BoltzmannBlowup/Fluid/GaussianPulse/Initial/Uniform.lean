module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Main
public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Factors
public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Local
public import BoltzmannBlowup.Fluid.GaussianPulse.Domination
public import BoltzmannBlowup.Fluid.Classical.Basic

/-!
# A single admissibility threshold for every derivative

For §5.2, `sec:perturbation`, the initial truncations must obey
simultaneously the estimates of every fixed derivative order. The
threshold in `shell_jet` at (3.6), `eq:data`, may depend on that order.
Here `uniform_shell` uses the uniform packet constants at exponent 4096,
which also cover all the earlier admissible shells.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.InitialEstimates

open Pulse Lift Jets

private theorem angular_le (n : ℕ) (p : Phase) :
    bracket (transverse p.2 p.1)^(-(4096:ℝ)) *
      bracket ((speed n)⁻¹ • p.1)^(-(4096:ℝ)) ≤ shape n p.1 p.2 := by
  have ht := bracket_pos (transverse p.2 p.1)
  have hr := bracket_pos ((speed n)⁻¹ • p.1)
  exact (mul_le_mul (Gain.decay_mono (by norm_num : (24:ℝ) ≤ 4096) _)
    (Gain.decay_mono (by norm_num : (24:ℝ) ≤ 4096) _) (by positivity)
    (by positivity)).trans (lift_shape n p.1 p.2)

private theorem speed_le {d : ℝ} (hd : d ≤ 1/128) (n : ℕ) :
    sc n γ * speed n ^ (-4:ℝ) ≤ sc n (-d) * (speed n ^ 3)⁻¹ := by
  rw [speed,sc_pow,sc_inv,sc_rpow,sc_mul,sc_mul]
  apply sc_le
  norm_num [γ,speedPower]
  linarith

/-- The lift bound with a constant uniform in all admissible indices. -/
theorem uniform_lift (S : Packets) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ d ≤ (1:ℝ)/128, ∀ n, (S.P n).K₀ ≤ speed n → ∀ p : Phase,
      Bound m ((S.P n).A (speed n) ∘ vary n p) (C * Jets.envelope d n p) := by
  obtain ⟨C,hC,hc⟩ := S.uniform m
  refine ⟨C,hC,fun d hd n hn p => ?_⟩
  have hs := (S.P n).A_smooth (speed n) hn
  refine ⟨_,EventuallyEq.rfl,hs.comp (vary_smooth n p),fun i hi => ?_⟩
  have h := jet_affine hs (increment n p) p i
  refine h.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (increment_le n p))).trans ?_)
  have hb := ((S.P n).bound i 4096).choose_spec.2 _ hn p.1 p.2
  have ha : ((S.P n).bound i 4096).choose ≤ C * sc n γ :=
    (le_max_left _ _).trans (hc n i hi)
  have hp := speed_pos n
  have ht := bracket_pos (transverse p.2 p.1)
  have hr := bracket_pos ((speed n)⁻¹ • p.1)
  have hd' := sc_pos n (-d)
  have hu : ((S.P n).bound i 4096).choose * speed n ^ (-4:ℝ) ≤
      C * (sc n (-d) * (speed n ^ 3)⁻¹) := by
    refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ speed n ^ (-4:ℝ))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (speed_le hd n) hC.le
  norm_num only [Nat.cast_ofNat] at hb
  rw [mul_assoc (_ * speed n ^ (-4:ℝ))] at hb
  rw [Jets.envelope,← mul_assoc C]
  exact hb.trans (mul_le_mul hu (angular_le n p) (by positivity) (by positivity))

/-- The same constant works before the derivative-dependent thresholds,
for all choices of the density exponent at most one over 128. -/
theorem uniform_profile (S : Packets) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ d ≤ (1:ℝ)/128, ∀ n, (S.P n).K₀ ≤ speed n → ∀ p : Phase,
      Bound m (profile S d n ∘ vary n p) (C * gaussian n p.1 * Jets.envelope d n p) := by
  obtain ⟨A,hA,ha⟩ := uniform_lift S m
  obtain ⟨B,hB,hb⟩ := gaussian_bound m
  obtain ⟨D,hD,hD'⟩ := positivePart_bound m
  refine ⟨2^m * B * A + D,by positivity,fun d hd n hn p => ?_⟩
  exact (((hb n p).mul (ha d hd n hn p)).add (hD' d n p)).mono (le_of_eq (by ring))

/-- Every admissible shell enjoys the all-order physical estimate with
the exact dyadic power of the velocity scale. -/
theorem uniform_shell (S : Packets) {ε : ℝ} (hε : 0 < ε) (T : ℝ) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ d ≤ (1:ℝ)/128, ∀ n, (S.P n).K₀ ≤ speed n →
      ∀ t ∈ Icc 0 T, ∀ x v,
      ‖iteratedFDeriv ℝ m (Function.uncurry (shell ε T S d n t)) (x,v)‖ ≤
        C * sc n ((m:ℝ)-d-3*(1+speedPower)) * Real.exp (-‖Y ε T t x v‖^2/2) *
          profile12 n (chart ε T n t x v).1 (chart ε T n t x v).2 := by
  obtain ⟨C,hC,hc⟩ := uniform_profile S m
  have hp := pullSize_pos ε T
  let D := C * pullSize ε T^m * Real.exp ((m:ℝ)^2/2)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D * (ε^3)⁻¹,by positivity,fun d hd n hn t ht x v => ?_⟩
  have hr := sc_pos n ((m:ℝ)-d)
  have hv := velocity_pos hε n
  have he : D * sc n ((m:ℝ)-d) * (velocity ε n ^ 3)⁻¹ =
      D * (ε^3)⁻¹ * sc n ((m:ℝ)-d-3*(1+speedPower)) := by
    rw [velocity,mul_pow,mul_inv,sc_pow,sc_inv,show (m:ℝ)-d-3*(1+speedPower) =
      (m:ℝ)-d + -((1+speedPower) * (3:ℕ)) by push_cast; ring,← sc_mul]
    ring
  rw [← he]
  exact (physical_bound hε ht hn hC (hc d hd n hn) x v).trans
    (mul_le_mul_of_nonneg_left (shape_le n (chart ε T n t x v)) (by positivity))

end BoltzmannBlowup.Fluid.GaussianPulse.InitialEstimates
