module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Profile
public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Return

/-!
# Packet spatial derivatives in the Gaussian superposition

For (3.4), `eq:pulse`, `profile_spatial` gives the weight of the
estimate after (3.6) for all derivatives in packet position. The
individual signed and positive terms even retain the original
angular factors from (3.4).
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift Jets

variable {S : Packets} {d : ℝ}

/-- Return to derivatives in packet position at the same velocity. -/
theorem Jets.spatial_of_bound {f : Phase → ℝ} {n j : ℕ} {C : ℝ} (hC : 0 < C) (y z : Vel)
    (h : Bound j (f ∘ vary n (y,z)) (C * gaussian n y * envelope d n (y,z))) :
    ‖iteratedFDeriv ℝ j (fun a => f (a,z)) y‖ ≤
      (C * Real.exp ((j:ℝ)^2/2)) * sc n (-d) * (speed n ^ 3)⁻¹ *
      Real.exp (-‖radius n • y‖^2/2) * shape n y z := by
  have hb := Bound.pullback (p := (y,z)) h hC.le (envelope_pos _ _ _).le
    zero_le_one (spatial n (y,z)) (spatial_le n (y,z))
  have he : (fun a => (f ∘ vary n (y,z)) (spatial n (y,z) a)) =
      (fun a => (fun b => f (b,z)) (y+a)) := by
    funext a
    rw [Function.comp_apply,vary_spatial]
  rw [he,iteratedFDeriv_comp_add_left (f := fun b => f (b,z)),add_zero,envelope,one_pow] at hb
  exact hb.trans_eq (by dsimp only; ring)

/-- Spatial derivatives of the positive term retain exponent 24 in
both angular factors. -/
theorem positivePart_spatial (j : ℕ) :
    ∃ C > (0:ℝ), ∀ d : ℝ, ∀ n : ℕ, ∀ y z,
      ‖iteratedFDeriv ℝ j (fun a => positivePart d n (a,z)) y‖ ≤
        C * sc n (-d) * (speed n ^ 3)⁻¹ * Real.exp (-‖radius n • y‖^2/2) * shape n y z := by
  obtain ⟨C,hC,hc⟩ := positivePart_bound j
  exact ⟨C * Real.exp ((j:ℝ)^2/2),by positivity,fun d n y z => spatial_of_bound hC y z (hc d n _)⟩

/-- The signed term has the same estimate for every sufficiently high shell. -/
theorem signedPart_spatial (hS : Slow S) (hd : d ≤ 1/128) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ y z,
      ‖iteratedFDeriv ℝ j (fun a => signedPart S n (a,z)) y‖ ≤
        C * sc n (-d) * (speed n ^ 3)⁻¹ * Real.exp (-‖radius n • y‖^2/2) * shape n y z := by
  obtain ⟨C,hC,hc⟩ := signedPart_bound hS hd j
  refine ⟨C * Real.exp ((j:ℝ)^2/2),by positivity,?_⟩
  filter_upwards [hc] with n hn
  exact fun y z => spatial_of_bound hC y z (hn _)

/-- The spatial derivative estimate in packet coordinates with the
two angular factors at exponent twelve. -/
theorem profile_spatial (hS : Slow S) (hd : d ≤ 1/128) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ y z,
      ‖iteratedFDeriv ℝ j (fun a => profile S d n (a,z)) y‖ ≤
        C * sc n (-d) * (speed n ^ 3)⁻¹ * Real.exp (-‖radius n • y‖^2/2) *
          profile12 n y z := by
  obtain ⟨C,hC,hc⟩ := profile_bound hS hd j
  refine ⟨C * Real.exp ((j:ℝ)^2/2),by positivity,?_⟩
  filter_upwards [hc] with n hn
  intro y z
  have hs := speed_pos n
  have hr := sc_pos n (-d)
  exact (spatial_of_bound hC y z (hn _)).trans
    (mul_le_mul_of_nonneg_left (shape_le n (y,z)) (by positivity))

end BoltzmannBlowup.Fluid.GaussianPulse
