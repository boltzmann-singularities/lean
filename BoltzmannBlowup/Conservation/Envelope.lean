module

public import BoltzmannBlowup.Conservation.Transport
public import BoltzmannBlowup.Mild.Bounds
public import BoltzmannBlowup.Singularity.Shells
public import BoltzmannBlowup.Singularity.TailBound

/-!
# The weighted supremum and the energy obstruction

Section 2.3 takes the pointwise supremum of the ratio to the transported
weight. `weightedSup_le_iff` identifies upper bounds for this supremum
with the pointwise inequalities used for (2.5), `eq:map`. The upper
bound in (2.6), `eq:bounds`, alone cannot prove finite energy.
`envelope_energy_not_integrable` gives a counterexample at every time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace BoltzmannBlowup

/-- The pointwise weighted supremum for all nonnegative times,
allowing infinite values outside the weighted space. -/
def weightedSup (k : Kernel) (f : Gas) : ℝ≥0∞ :=
  ⨆ z : {p : ℝ × Vel × Vel | p.1 ∈ Ici (0 : ℝ)},
    ENNReal.ofReal (|f z.val.1 z.val.2.1 z.val.2.2| /
      envelope k z.val.1 z.val.2.1 z.val.2.2)

/-- A finite upper bound for the pointwise supremum is equivalent to
the envelope inequality everywhere on the half-line. -/
theorem weightedSup_le_iff (k : Kernel) (f : Gas) {R : ℝ} (hR : 0 ≤ R) :
    weightedSup k f ≤ ENNReal.ofReal R ↔
    ∀ t ∈ Ici (0 : ℝ), ∀ x v, |f t x v| ≤ R * envelope k t x v := by
  rw [weightedSup, iSup_le_iff]
  constructor
  · intro h t ht x v
    exact (div_le_iff₀ (envelope_pos k t x v)).mp
      ((ENNReal.ofReal_le_ofReal_iff hR).mp (h ⟨(t,x,v),ht⟩))
  · rintro h ⟨⟨t,x,v⟩,ht⟩
    exact (ENNReal.ofReal_le_ofReal_iff hR).mpr
      ((div_le_iff₀ (envelope_pos k t x v)).mpr (h t ht x v))

/-- The Borel ball used in the iteration bounds the weighted supremum. -/
theorem GasBall.weightedSup_le {k : Kernel} {R : ℝ} {f : Gas} (hf : GasBall k R f) :
    weightedSup k f ≤ ENNReal.ofReal R :=
  (weightedSup_le_iff k f hf.radius_nonneg).mpr fun t _ => hf.abs_le t

/-- The gap bound used in the contraction controls the weighted
supremum of the difference on the half-line. -/
theorem GasGap.weightedSup_le {k : Kernel} {D : ℝ} {f g : Gas}
    (hfg : GasGap k D f g) (hD : 0 ≤ D) :
    weightedSup k (f - g) ≤ ENNReal.ofReal D :=
  (weightedSup_le_iff k (f - g) hD).mpr fun t _ => hfg t

/-- The envelope itself has infinite kinetic energy at every time.
A free shear separates the Gaussian from the nonintegrable velocity tail. -/
theorem envelope_energy_not_integrable (k : Kernel) (t : ℝ) :
    ¬ Integrable (fun z : Vel × Vel => ‖z.2‖ ^ 2 * envelope k t z.1 z.2)
      (volume.prod volume) := by
  intro hi
  have h := (measurePreserving_flight_shear (t - 1)).integrable_comp_of_integrable hi
  obtain ⟨x,hx⟩ := h.prod_right_ae.exists
  have hv : Integrable (fun v : Vel => ‖v‖ ^ 2 * profile k v) := by
    refine (hx.div_const (Real.exp (-‖x‖ ^ 2))).congr (Eventually.of_forall fun v => ?_)
    change ‖v‖ ^ 2 * envelope k t (x + (t - 1) • v) v / Real.exp (-‖x‖ ^ 2) = _
    have he : focusY t (x + (t - 1) • v) v = x := by unfold focusY; module
    rw [envelope, he, ← mul_assoc, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  obtain ⟨c, hc, hshell⟩ := shell_lower k
  refine not_integrable_of_shell_lower hc ?_ hv
  intro n v hlo hhi
  have h1 : 1 ≤ ‖v‖ := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hlo
  have hs : speed k v ≤ ‖v‖ ^ 2 := by
    simpa only [speed, Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le h1 (show k.γ ≤ 2 by linarith [k.le_one])
  exact (hshell n v hlo hhi).trans (mul_le_mul_of_nonneg_right hs (profile_pos k v).le)

/-- Even an arbitrarily small positive ball contains a gas with
infinite energy at every time. The pointwise upper bound by itself
therefore cannot supply the conservation argument. -/
theorem exists_infinite_energy_in_ball (k : Kernel) {R : ℝ} (hR : 0 < R) :
    ∃ f : Gas, GasBall k R f ∧ ∀ t : ℝ,
      ¬ Integrable (fun z : Vel × Vel => ‖z.2‖ ^ 2 * f t z.1 z.2) (volume.prod volume) := by
  let f : Gas := fun t x v => R * envelope k t x v
  refine ⟨f, ⟨?_,fun t x v => ⟨mul_nonneg hR.le (envelope_pos k t x v).le, le_rfl⟩⟩, ?_⟩
  · unfold BorelGas f envelope profile bracket focusY
    fun_prop
  · intro t hi
    apply envelope_energy_not_integrable k t
    refine (hi.div_const R).congr (Eventually.of_forall fun z => ?_)
    change ‖z.2‖ ^ 2 * (R * envelope k t z.1 z.2) / R = _
    rw [mul_left_comm, mul_div_cancel_left₀ _ hR.ne']

end BoltzmannBlowup
