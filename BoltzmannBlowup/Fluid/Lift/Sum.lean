module

public import BoltzmannBlowup.Fluid.Lift.Separated

/-!
# Finite superposition of the signed lifts

For §3, `sec:inverse`, `eq:lift`, `eq:liftdecay` and `eq:net`,
the set of packet currents is closed under finite sums. The new threshold
is the larger of the two speed thresholds and the constants add at every
derivative order. The main result is `sum_packets`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.Lift

/-- A packet with identically zero current. -/
theorem exists_empty_packet : ∃ P : Packet, ∀ s, P.U s = 0 := by
  let φ : TimeProfile := ⟨0, 1, by
    have he : complexify (0 : 𝓢(ℝ,ℝ)) = 0 := map_zero (postcompCLM Complex.ofRealCLM)
    intro ξ hξ
    rw [he, FourierTransform.fourier_zero, zero_apply] at hξ
    exact (hξ rfl).elim⟩
  let u : Spectrum := ⟨0, 1, zero_lt_one, by simp,
    fun _ => HasCompactSupport.of_support_subset_isCompact (isCompact_singleton (x := (0:Vel)))
      (by simp),
    by simp [contraction]⟩
  refine ⟨separated φ u, fun s => ?_⟩
  rw [separated_U]
  change (0:ℝ) • u.field = 0
  rw [zero_smul]

/-- Integrability of the transported zeroth moment. -/
theorem Packet.mass_integrable (P : Packet) {K : ℝ} (hK : P.K₀ ≤ K) (s : ℝ) (y : Vel) :
    Integrable (fun z => P.A K (y + s • z,z)) := by
  simpa using observable_integrable (P.A_smooth K hK).continuous (P.support K hK) s y
    (g := fun _ => (1:ℝ)) continuous_const

/-- Integrability of the transported first moment. -/
theorem Packet.current_integrable (P : Packet) {K : ℝ} (hK : P.K₀ ≤ K) (s : ℝ) (y : Vel) :
    Integrable (fun z => P.A K (y + s • z,z) • z) :=
  observable_integrable (P.A_smooth K hK).continuous (P.support K hK) s y continuous_id

/-- Addition of two packet realisations. -/
def combine (P Q : Packet) : Packet where
  U s := P.U s + Q.U s
  A K := P.A K + Q.A K
  K₀ := max P.K₀ Q.K₀
  one_le := P.one_le.trans (le_max_left _ _)
  U_mem s := (P.U_mem s).add (Q.U_mem s)
  A_smooth K hK := (P.A_smooth K (le_trans (le_max_left _ _) hK)).add
    (Q.A_smooth K (le_trans (le_max_right _ _) hK))
  support K hK y z h := by
    by_cases hp : P.A K (y,z) = 0
    · exact Q.support K (le_trans (le_max_right _ _) hK) y z
        (fun hq => h (by simp [hp, hq]))
    · exact P.support K (le_trans (le_max_left _ _) hK) y z hp
  P_zero K hK s y := by
    obtain ⟨hp,hq⟩ := max_le_iff.mp hK
    simp only [Pi.add_apply]
    rw [integral_add (P.mass_integrable hp s y) (Q.mass_integrable hq s y),
      P.P_zero K hp, Q.P_zero K hq, add_zero]
  J_eq K hK s y := by
    obtain ⟨hp,hq⟩ := max_le_iff.mp hK
    simp only [Pi.add_apply, add_smul]
    rw [integral_add (P.current_integrable hp s y) (Q.current_integrable hq s y),
      P.J_eq K hp, Q.J_eq K hq]
  bound j L := by
    obtain ⟨C, hC, hc⟩ := P.bound j L
    obtain ⟨D, hD, hd⟩ := Q.bound j L
    refine ⟨C+D, add_pos hC hD, fun K hK y z => ?_⟩
    obtain ⟨hp,hq⟩ := max_le_iff.mp hK
    rw [iteratedFDeriv_add_apply
      ((P.A_smooth K hp).of_le (by exact_mod_cast le_top)).contDiffAt
      ((Q.A_smooth K hq).of_le (by exact_mod_cast le_top)).contDiffAt]
    refine (norm_add_le _ _).trans ((add_le_add (hc K hp y z) (hd K hq y z)).trans ?_)
    simp only [add_mul, le_rfl]
  joint_bound j L := by
    obtain ⟨C, hC, hc⟩ := P.joint_bound j L
    obtain ⟨D, hD, hd⟩ := Q.joint_bound j L
    refine ⟨C+D, add_pos hC hD, fun K hK y z => ?_⟩
    obtain ⟨hp,hq⟩ := max_le_iff.mp hK
    let G := fun p : (Vel →L[ℝ] Vel) × Vel => (y + p.1 y,z + p.1 z + p.2)
    have hG : ContDiff ℝ ∞ G := by unfold G; fun_prop
    change ‖iteratedFDeriv ℝ j ((P.A K ∘ G) + (Q.A K ∘ G)) 0‖ ≤ _
    rw [iteratedFDeriv_add_apply
      (((P.A_smooth K hp).comp hG).of_le (by exact_mod_cast le_top)).contDiffAt
      (((Q.A_smooth K hq).comp hG).of_le (by exact_mod_cast le_top)).contDiffAt]
    refine (norm_add_le (iteratedFDeriv ℝ j (P.A K ∘ G) 0)
      (iteratedFDeriv ℝ j (Q.A K ∘ G) 0)).trans ?_
    refine (add_le_add (hc K hp y z) (hd K hq y z)).trans ?_
    simp only [add_mul, le_rfl]

/-- Every finite sum of packet fields has a packet realisation. -/
theorem sum_packets {ι : Type} (p : ι → Packet) (S : Finset ι) :
    ∃ P : Packet, ∀ s, P.U s = ∑ i ∈ S, (p i).U s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using exists_empty_packet
  | @insert i S hi ih =>
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨combine (p i) Q, fun s => ?_⟩
    rw [Finset.sum_insert hi, ← hQ]
    rfl

end BoltzmannBlowup.Fluid.Lift
