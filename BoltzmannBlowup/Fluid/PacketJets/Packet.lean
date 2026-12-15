module

public import BoltzmannBlowup.Fluid.PacketJets.Blocks
public import BoltzmannBlowup.Fluid.PacketJets.Pure

/-!
# Mixed estimates for every packet

For `eq:liftdecay` (3.2), interpolate the two bounds in `Lift.Packet`
and keep the dependence on the separate constants linear. This proves
`packet_mixed` independently of the representation of the packet. In
`finite_mixed` the required derivative orders are bounded explicitly.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.PacketJets

open Lift

/-- Extra derivative orders used to make the Fourier majorant integrable. -/
def margin := Module.finrank ℝ Param + 1

private theorem move_bound (m L : ℕ) :
    ∃ C > (0:ℝ), ∀ P : Packet, ∀ A : ℝ, 0 ≤ A →
      (∀ i ≤ m+margin, Pulse.liftConstant P i (2*L) ≤ A) → ∀ K ≥ P.K₀, ∀ p,
      ‖iteratedFDeriv ℝ m (P.A K ∘ move p) 0‖ ≤ C * A * weight K L p := by
  obtain ⟨D,hD,C,hC,hc⟩ := block_bound m
  have hp := zero_lt_one.trans_le hD
  refine ⟨C * 20^L * (2*D)^(m+margin),by positivity,fun P A hA ha K hK p => ?_⟩
  have hs := P.A_smooth K hK
  have hw := weight_pos (zero_lt_one.trans_le (P.one_le.trans hK)) L p
  have hh {q : Param} (hq : ‖q‖ ≤ 1/2) := pure_move P hK (m := m+margin) (L := L) hA ha p hq
  have hb := hc _ (hs.comp (move_smooth p)) (A * (20^L * weight K L p) * (2*D)^(m+margin))
    (by positivity) (fun q hq => (hh hq).linear hs hq hD)
    (fun q hq => (hh hq).translation hs hq hD)
  exact hb.trans_eq (by ring)

/-- Uniform mixed estimates at all orders up to m. The constants depend
linearly on finitely many of the separate constants of the packet. -/
theorem finite_controlled (m L : ℕ) :
    ∃ C > (0:ℝ), ∀ P : Packet, ∀ A : ℝ, 0 ≤ A →
      (∀ i ≤ m+margin, Pulse.liftConstant P i (2*L) ≤ A) → ∀ K ≥ P.K₀, ∀ p,
      Through (pull (P.A K) p) 0 m (C * A * weight K L p) := by
  choose c _ hc using fun i => move_bound i L
  choose d _ hd using pull_bound
  obtain ⟨C,hC,hc'⟩ := common c m
  obtain ⟨D,hD,hd'⟩ := common d m
  refine ⟨D*C,mul_pos hD hC,fun P A hA ha K hK p i hi => ?_⟩
  have hw := weight_pos (zero_lt_one.trans_le (P.one_le.trans hK)) L p
  have hb : Through (P.A K ∘ move p) 0 i (C*A*weight K L p) := by
    intro j hj
    have hj' := hj.trans hi
    exact (hc j P A hA (fun k hk => ha k (by omega)) K hK p).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc' j hj') hA) hw.le)
  rw [mul_assoc D C A,mul_assoc D]
  have hpos : 0 ≤ C * A * weight K L p := by positivity
  exact (hd i _ (P.A_smooth K hK) p _ hpos hb).trans
    (mul_le_mul_of_nonneg_right (hd' i hi) hpos)

/-- The mixed constant for a fixed word and order is bounded uniformly
using just the separate bounds through the stated finite order. -/
theorem finite_mixed (Xs : List Param) (j L : ℕ) :
    ∃ C > (0:ℝ), ∀ P : Packet, ∀ A : ℝ, 0 ≤ A →
      (∀ i ≤ j+Xs.length+margin, Pulse.liftConstant P i (2*L) ≤ A) → ∀ K ≥ P.K₀, ∀ p,
      ‖iteratedFDeriv ℝ j (word Xs (P.A K)) p‖ ≤ C * A * weight K L p := by
  obtain ⟨D,hD,hd⟩ := word_bound Xs j
  obtain ⟨C,hC,hc⟩ := finite_controlled (j+Xs.length) L
  refine ⟨D*C,mul_pos hD hC,fun P A hA ha K hK p => ?_⟩
  have hw := weight_pos (zero_lt_one.trans_le (P.one_le.trans hK)) L p
  have hs := P.A_smooth K hK
  rw [mul_assoc D C A,mul_assoc D]
  refine (ordinary_le (word_smooth hs Xs) p j).trans ?_
  exact hd _ hs _ _ (by positivity) (hc P A hA ha K hK p) j le_rfl

/-- Every packet satisfies the full mixed parameter estimate. -/
theorem packet_controlled (P : Packet) : Controlled P.A P.K₀ := by
  intro j L
  obtain ⟨C,hC,hc⟩ := finite_controlled j L
  obtain ⟨A,hA,ha⟩ := common (fun i => Pulse.liftConstant P i (2*L)) (j+margin)
  exact ⟨C*A,mul_pos hC hA,fun K hK p => hc P A hA.le ha K hK p j le_rfl⟩

/-- The mixed form of (3.2) follows from the two packet inequalities
alone, so it applies to every packet in the approximation nets. -/
theorem packet_mixed (P : Packet) : Mixed P.A P.K₀ :=
  (packet_controlled P).mixed (zero_lt_one.trans_le P.one_le) P.A_smooth

end BoltzmannBlowup.Fluid.PacketJets
