module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Scalar
public import BoltzmannBlowup.Fluid.GaussianPulse.Transport

/-!
# Derivatives of the signed Gaussian term

For (3.6), `eq:data`, take the lift estimate at decay order 24
for a finite range of derivative orders. The spare power of $K$
absorbs the subpower constants. This gives `lift_bound` and,
after inserting the Gaussian, `signedPart_bound`.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.Jets

open Pulse Lift

/-- Amplitude of the algebraic profile before inserting the cutoff. -/
def envelope (d : ℝ) (n : ℕ) (p : Phase) :=
  sc n (-d) * (speed n ^ 3)⁻¹ * shape n p.1 p.2

/-- The algebraic amplitude is strictly positive. -/
theorem envelope_pos (d : ℝ) (n : ℕ) (p : Phase) : 0 < envelope d n p := by
  have hs := speed_pos n
  have hr := sc_pos n (-d)
  unfold envelope shape
  positivity

variable {S : Packets} {d : ℝ}

/-- All fixed finite orders of the signed lift are controlled with
the same prefactor as the positive correction. -/
theorem lift_bound (hS : Slow S) (hd : d ≤ 1/128) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ p : Phase,
      Bound m ((S.P n).A (speed n) ∘ vary n p) (envelope d n p) := by
  have hh : ∀ᶠ n in atTop, ∀ i ∈ Iic m, ∀ y z : Vel,
      ‖iteratedFDeriv ℝ i ((S.P n).A (speed n)) (y,z)‖ ≤
        sc n (1/256-4*speedPower) * bracket (transverse z y)^(-(24:ℝ)) *
          bracket ((speed n)⁻¹ • y)^(-(24:ℝ)) := by
    refine (eventually_all_finite (finite_Iic m)).mpr fun i _ => ?_
    simpa only [Nat.cast_ofNat] using signed_bound hS (by norm_num : (0:ℝ)<1/256) i 24
  filter_upwards [hh,admissible S] with n hn ha
  intro p
  have hs := (S.P n).A_smooth (speed n) ha
  refine ⟨_,EventuallyEq.rfl,hs.comp (vary_smooth n p),fun i hi => ?_⟩
  have h := jet_affine hs (increment n p) p i
  refine h.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (increment_le n p))).trans ?_)
  refine (hn i hi p.1 p.2).trans ?_
  rw [mul_assoc,envelope]
  have he : sc n (1/256-4*speedPower) ≤ sc n (-d) * (speed n ^ 3)⁻¹ := by
    rw [speed,sc_pow,sc_inv,sc_mul]
    apply sc_le
    norm_num [speedPower]
    linarith
  have hb := bracket_pos (transverse p.2 p.1)
  have hu := bracket_pos ((speed n)⁻¹ • p.1)
  have ht := speed_pos n
  have hr := sc_pos n (-d)
  exact mul_le_mul he (lift_shape n p.1 p.2) (by positivity) (by positivity)

/-- Derivative bounds after multiplication by the full Gaussian, with
no loss of angular weight in the signed part. -/
theorem signedPart_bound (hS : Slow S) (hd : d ≤ 1/128) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ p : Phase,
      Bound m (signedPart S n ∘ vary n p) (C * gaussian n p.1 * envelope d n p) := by
  obtain ⟨C,hC,hc⟩ := gaussian_bound m
  refine ⟨2^m * C,by positivity,?_⟩
  filter_upwards [lift_bound hS hd m] with n hn
  intro p
  rw [mul_assoc (2^m) C]
  exact (hc n p).mul (hn p)

end BoltzmannBlowup.Fluid.GaussianPulse.Jets
