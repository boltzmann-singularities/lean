module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Axial
public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Signed

/-!
# The whole Gaussian packet in local phase coordinates

In the all-order estimate after (3.6), `eq:data`, neither the Gaussian
nor the angular weights need to be weakened until we return to the
physical variables. The combined estimate is `profile_bound`.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.Jets

open Pulse Lift

/-- The correction vanishes in a neighbourhood of every point strictly
outside the velocity annulus. -/
theorem correction_zero {n : ℕ} {p : Phase} (d : ℝ)
    (h : ¬(speed n / 2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 4*speed n)) :
    correction d n ∘ vary n p =ᶠ[𝓝 0] 0 := by
  let s := {q : Phase | ‖q.2‖ ∈ Icc (speed n / 2) (4*speed n)}
  have hc : IsClosed s := isClosed_Icc.preimage continuous_snd.norm
  have hh : vary n p 0 ∈ sᶜ := by rw [vary,map_zero,add_zero]; exact h
  filter_upwards [((vary_smooth n p).continuous.tendsto 0).eventually
    (hc.isOpen_compl.mem_nhds hh)] with q hq
  exact Classical.byContradiction fun h' =>
    hq (correction_support (p := vary n p q) (d := d) h')

/-- The derivatives of the correction preserve both negative powers. -/
theorem correction_bound (m : ℕ) :
    ∃ C > (0:ℝ), ∀ d : ℝ, ∀ n : ℕ, ∀ p : Phase,
      Bound m (correction d n ∘ vary n p) (C * envelope d n p) := by
  obtain ⟨A,hA,ha⟩ := radial_bound m
  obtain ⟨B,hB,hb⟩ := axial_bound m
  obtain ⟨D,hD,hd⟩ := cutoff_bound m
  refine ⟨2^m * D * (2^m * A * B),by positivity,fun d n p => ?_⟩
  by_cases h : speed n / 2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 4*speed n
  · have hp := speed_pos n
    have hr := sc_pos n (-d)
    have hj := (hd n p h.2).scale (by positivity : 0 ≤ sc n (-d) * (speed n ^ 3)⁻¹)
    have hs := (ha n p h.1).mul (hb n p h.1)
    have hu : Bound m (correction d n ∘ vary n p)
        (2^m * (sc n (-d) * (speed n ^ 3)⁻¹ * D) *
          (2^m * (A * radialWeight p) * (B * axialWeight n p))) := hj.mul hs
    exact hu.mono (by
      rw [envelope,show shape n p.1 p.2 = radialWeight p * axialWeight n p from rfl]
      exact le_of_eq (by ring))
  · have he := envelope_pos d n p
    exact Bound.zero (correction_zero d h) (by positivity)

/-- The full Gaussian times the correction. -/
theorem positivePart_bound (m : ℕ) :
    ∃ C > (0:ℝ), ∀ d : ℝ, ∀ n : ℕ, ∀ p : Phase,
      Bound m (positivePart d n ∘ vary n p) (C * gaussian n p.1 * envelope d n p) := by
  obtain ⟨A,hA,ha⟩ := gaussian_bound m
  obtain ⟨B,hB,hb⟩ := correction_bound m
  refine ⟨2^m * A * B,by positivity,fun d n p => ?_⟩
  exact ((ha n p).mul (hb d n p)).mono (le_of_eq (by ring))

/-- The common bound for the original profile and its local phase
derivatives. Both contributions use the same decay weights. -/
theorem profile_bound {S : Packets} (hS : Slow S) {d : ℝ} (hd : d ≤ 1/128) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ p : Phase,
      Bound m (profile S d n ∘ vary n p) (C * gaussian n p.1 * envelope d n p) := by
  obtain ⟨A,hA,ha⟩ := signedPart_bound hS hd m
  obtain ⟨B,hB,hb⟩ := positivePart_bound m
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha] with n hn
  intro p
  exact ((hn p).add (hb d n p)).mono (le_of_eq (by ring))

end BoltzmannBlowup.Fluid.GaussianPulse.Jets
