module

public import BoltzmannBlowup.Fluid.LerayMicro.Basic

/-!
# Velocity dispersion along a fixed short flight

For the microscopic limit in Remark 4 (`sec:conclude`), a positive
flight length s is chosen before taking ε to zero. Changing velocity
to the arrival position costs s⁻³. This permits a product of two local
energy densities to be integrated using only their spatial L¹ norms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {H : Gas} {C ε s U R : ℝ}

/-- Product of the local energies at the initial and final points of a flight. -/
def interaction (ε s : ℝ) (H : Gas) (p : ST × Vel) :=
  density H p.1 * density H (move ε s p).1

/-- Nonnegativity of both factors. -/
theorem interaction_nonneg (ε s : ℝ) (H : Gas) (p : ST × Vel) :
    0 ≤ interaction ε s H p := mul_nonneg (density_nonneg ..) (density_nonneg ..)

/-- Integrating the arrival density with respect to the velocity. -/
theorem Control.spread (h : Control C H) (hs : 0 < s) (ε : ℝ) (z : ST) :
    Integrable (fun v => density H (move ε s (z,v)).1) ∧
    (∫ v, density H (move ε s (z,v)).1) ≤ (s^3)⁻¹ * C := by
  obtain ⟨hi,hc⟩ := h.density_slice (z.1 + ε*s)
  refine ⟨(hi.comp_add_left z.2).comp_smul hs.ne',?_⟩
  change (∫ v : Vel, density H (z.1+ε*s,z.2 + s • v)) ≤ _
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun x => density H (z.1+ε*s,z.2+x)) s (hR := hs.le),
    show Module.finrank ℝ Vel = 3 by simp [Vel],smul_eq_mul,
    integral_add_left_eq_self (fun x => density H (z.1+ε*s,x)) z.2]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- The interaction has a global integral bound for each positive
flight length, uniform in the time scale. -/
theorem Control.dispersion (h : Control C H) (hU : 0 ≤ U) (hs : 0 < s) (ε : ℝ) :
    Integrable (interaction ε s H) (full U) ∧
    (∫ p, interaction ε s H p ∂full U) ≤ U*C * ((s^3)⁻¹ * C) := by
  have hm : Measurable (interaction ε s H) :=
    (h.density_meas.comp measurable_fst).mul (h.density_meas.comp
      (measurable_fst.comp (move ε s).measurable))
  obtain ⟨hi,hc⟩ := h.density_slab hU
  have hb := Moments.integrate_bounds hm.aestronglyMeasurable
    (interaction_nonneg ε s H) (hi.mul_const ((s^3)⁻¹*C)) (ae_of_all _ fun z => by
      obtain ⟨hv,he⟩ := h.spread hs ε z
      refine ⟨hv.const_mul (density H z),?_⟩
      simp only [interaction,integral_const_mul]
      exact mul_le_mul_of_nonneg_left he (density_nonneg ..))
  refine ⟨hb.1,hb.2.trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) h.nonneg)

/-- Pullback of the extended slab under free transport. -/
def pullback (ε s U : ℝ) : Measure (ST × Vel) :=
  volume.restrict (move ε s ⁻¹' ((Icc 0 (U+1) ×ˢ (univ : Set Vel)) ×ˢ univ))

/-- The pullback measure preserves the integrals of arbitrary fields. -/
theorem pullback_preserving (ε s U : ℝ) :
    MeasurePreserving (move ε s) (pullback ε s U) (full (U+1)) := by
  rw [full_eq]
  exact (move_preserving ε s).restrict_preimage
    ((measurableSet_Icc.prod MeasurableSet.univ).prod MeasurableSet.univ)

/-- A forward displacement of elapsed time at most one stays inside
the enlarged time slab. -/
theorem full_le_pullback (ht : ε*s ∈ Icc 0 1) (U : ℝ) : full U ≤ pullback ε s U := by
  rw [full_eq]
  refine Measure.restrict_mono_set _ fun p h => ?_
  exact ⟨⟨⟨add_nonneg h.1.1.1 ht.1,add_le_add h.1.1.2 ht.2⟩,trivial⟩,trivial⟩

/-- Integral estimate on a forward flight by the full enlarged slab. -/
theorem shift_full {u : ST × Vel → ℝ} (ht : ε*s ∈ Icc 0 1)
    (hi : Integrable u (full (U+1))) (hn : ∀ p, 0 ≤ u p) :
    Integrable (u ∘ move ε s) (full U) ∧
    (∫ p, u (move ε s p) ∂full U) ≤ ∫ p, u p ∂full (U+1) := by
  have hp := pullback_preserving ε s U
  have hu := hp.integrable_comp_of_integrable hi
  have hle := full_le_pullback ht U
  exact ⟨hu.mono_measure hle,(integral_mono_measure hle
    (ae_of_all _ fun _ => hn _) hu).trans_eq (hp.integral_comp' u)⟩

/-- The same integrated estimate for the bounded phase box. -/
theorem move_full {u : ST × Vel → ℝ} (he : ε ∈ Icc 0 1) (hs : s ∈ Icc 0 1)
    (hi : Integrable u (full (U+1))) (hn : ∀ p, 0 ≤ u p) (R : ℝ) :
    Integrable (u ∘ move ε s) (phaseBox U R) ∧
    (∫ p, u (move ε s p) ∂phaseBox U R) ≤ ∫ p, u p ∂full (U+1) := by
  have ht : ε*s ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg he.1 hs.1,(mul_le_of_le_one_left hs.1 he.2).trans hs.2⟩
  have hm := shift_full ht hi hn
  exact ⟨hm.1.mono_measure (phaseBox_le U R),
    (integral_mono_measure (phaseBox_le U R) (ae_of_all _ fun _ => hn _) hm.1).trans hm.2⟩

/-- The difference along the flight has an integrable square. -/
theorem Control.change_int (h : Control C H) (hU : 0 ≤ U) (he : ε ∈ Icc 0 1)
    (hs : s ∈ Icc 0 1) (R : ℝ) :
    Integrable (fun p => change ε s H p ^ 2) (phaseBox U R) := by
  have hm := move_full he hs (h.energy (add_nonneg hU zero_le_one)).int
    (fun _ => sq_nonneg _) R
  have h₁ : MemLp (field H ∘ move ε s) 2 (phaseBox U R) :=
    (memLp_two_iff_integrable_sq (h.meas.comp (move ε s).measurable).aestronglyMeasurable).mpr hm.1
  have h₂ := (h.energy hU).memLp.mono_measure (phaseBox_le U R)
  exact (h₁.sub h₂).integrable_sq

end BoltzmannBlowup.Fluid.LerayMicro
