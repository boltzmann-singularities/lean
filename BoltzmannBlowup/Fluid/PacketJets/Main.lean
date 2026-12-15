module

public import BoltzmannBlowup.Fluid.PacketJets.Packet
public import BoltzmannBlowup.Fluid.PacketJets.Plane
public import BoltzmannBlowup.Fluid.Conclusion.Incoming

/-!
# Mixed ordinary and joint derivatives on the actual shells

For §3, `eq:liftdecay` (3.2) and `eq:net` (3.3), `joint_lift` gives
the literal transverse-plane formula together with the mixed estimate.
The same estimates have subpower constants for the shells used in
`eq:pulse`. This follows in `incoming_mixed` without changing the
approximating sequence or the incoming population.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.PacketJets

open Lift Pulse

/-- Uniform subpower growth for all mixed derivatives at every fixed
order of differentiation and decay, for every admissible velocity scale. -/
def SlowMixed (S : Packets) : Prop :=
  ∀ (Xs : List Param) (j L : ℕ), ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ K ≥ (S.P n).K₀, ∀ y z,
    ‖iteratedFDeriv ℝ j (word Xs ((S.P n).A K)) (y,z)‖ ≤ sc n η * K^(-4:ℝ) *
      bracket (transverse z y)^(-(L:ℝ)) * bracket (K⁻¹ • y)^(-(L:ℝ))

/-- The mixed estimate costs a finite number of the constants already
controlled in the diagonal choice. -/
theorem slow_mixed {S : Packets} (h : Slow S) : SlowMixed S := by
  intro Xs j L η hη
  obtain ⟨C,_,hc⟩ := finite_mixed Xs j L
  have he : ∀ᶠ n in atTop, ∀ i ∈ Iic (j+Xs.length+margin),
      liftConstant (S.P n) i (2*L) ≤ sc n (η/2) :=
    (eventually_all_finite (finite_Iic _)).mpr fun i _ => h i _ _ (half_pos hη)
  filter_upwards [he,eventually_mul_sc_le (half_lt_self hη) C] with n hn hC
  intro K hK y z
  have hw := weight_pos (zero_lt_one.trans_le ((S.P n).one_le.trans hK)) L (y,z)
  refine (hc _ _ (sc_nonneg n _) hn K hK (y,z)).trans ?_
  exact (mul_le_mul_of_nonneg_right hC hw.le).trans_eq (by simp only [weight,mul_assoc])

/-- Profile approximation, slow growth and the mixed bounds hold along
one and the same sequence, with no thinning of the dyadic scales. -/
theorem exists_slow_packets_mixed {T : ℝ} {u : Field} (hT : 0 < T) (hu : Profile T u) :
    ∃ S : Packets, Tracks T u S ∧ Slow S ∧ SlowMixed S := by
  obtain ⟨S,hS,hh⟩ := exists_slow_packets Lift.approximation hT hu
  exact ⟨S,hS,hh,slow_mixed hh⟩

/-- The singular pulse and all its upper truncations use packets whose
mixed derivative constants grow more slowly than every positive power. -/
theorem incoming_mixed {ε T δ : ℝ} {u : Field} {b : Bool} {H : Gas}
    (h : Incoming ε T u b δ H) :
    ∃ S : Packets, Tracks T u S ∧ Slow S ∧ SlowMixed S ∧ ∃ N, ReadyFrom S N ∧
      H = pulse ε T S (densityPower b) N ∧
      ∀ J, PhasePulse.Data ε T δ (1/512) b (cut ε T S (densityPower b) N J) := by
  obtain ⟨S,hS,hh,hr⟩ := h.representation
  exact ⟨S,hS,hh,slow_mixed hh,hr⟩

end BoltzmannBlowup.Fluid.PacketJets
