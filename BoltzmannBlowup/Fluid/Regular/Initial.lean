module

public import BoltzmannBlowup.Fluid.Regular.Envelope

/-!
# Initial density and its pointwise errors

For `sec:regular`, the prepared density is a positive polynomial correction
of the Maxwellian. Its entropy, after subtracting the limiting kinetic
energy density, and its weighted linearization error are bounded by the
same integrable function times the square root of the Knudsen number.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Regular

open Expansion (lead)

/-- The full initial density of the prepared family. -/
def initialDensity (ε : ℝ) (u : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) (x v : Vel) : ℝ :=
  M v * (1 + ε * corrected ε (lead (u x) (a * ψ x) v))

/-- Linearization error of the initial density. -/
def initialDeviation (ε : ℝ) (u : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) (x v : Vel) : ℝ :=
  ε⁻¹ * (initialDensity ε u ψ a x v - M v) - M v * ⟪v,u x⟫

/-- Kinetic energy density on phase space whose velocity integral
is the initial macroscopic energy. -/
def limitDensity (u : Vel → Vel) (z : Phase) : ℝ :=
  M z.2 * (⟪z.2,u z.1⟫^2/2)

/-- The pointwise rescaled entropy error. -/
def entropyGap (ε : ℝ) (u : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) (z : Phase) : ℝ :=
  (ε^2)⁻¹ * entropyTerm z.2 (initialDensity ε u ψ a z.1 z.2) - limitDensity u z

variable {u : Vel → Vel} {ψ : Vel → ℝ} {ε R L a : ℝ}

/-- The prepared fluctuation indeed gives the stated physical density. -/
theorem initialDensity_eq (ε : ℝ) (u : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) (x v : Vel) :
    M v + ε * sqrtM v * Expansion.datum ε u ψ a x v = initialDensity ε u ψ a x v := by
  simp only [Expansion.datum,initialDensity,corrected,← sqrtM_sq]
  ring

/-- Outside the spatial support the density equals the Maxwellian. -/
theorem initialDensity_outside {x : Vel} (hu : u x = 0) (hψ : ψ x = 0) (ε a : ℝ) (v : Vel) :
    initialDensity ε u ψ a x v = M v := by
  simp [initialDensity,lead,hu,hψ,corrected]

private theorem deviation_eq (hε : 0 < ε) (u : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) (x v : Vel) :
    initialDeviation ε u ψ a x v =
      M v * (corrected ε (lead (u x) (a * ψ x) v) - ⟪v,u x⟫) := by
  rw [initialDeviation,initialDensity]
  field_simp
  ring

private theorem entropy_eq (ε : ℝ) (u : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) (z : Phase) :
    entropyGap ε u ψ a z =
      M z.2 * ((ε^2)⁻¹ * scalarEntropy (ε * corrected ε
        (lead (u z.1) (a * ψ z.1) z.2)) - ⟪z.2,u z.1⟫^2/2) := by
  rw [entropyGap,entropyTerm,initialDensity,mul_div_cancel_left₀ _ (M_pos z.2).ne',
    limitDensity,scalarEntropy]
  ring

private theorem SeedBounds.majorize (hs : SeedBounds u ψ R L) {b : ℝ} {f : Phase → ℝ}
    (hout : ∀ x v, u x = 0 → ψ x = 0 → f (x,v) = 0)
    (hin : ∀ x v, ‖f (x,v)‖ ≤ b * (velocityEnvelope L v ^ 6 * M v)) (z : Phase) :
    ‖f z‖ ≤ b * seedMajorant R L z := by
  rcases z with ⟨x,v⟩
  by_cases hx : x ∈ closedBall (0:Vel) R
  · simp only [seedMajorant,indicator_of_mem hx,one_mul]
    exact hin x v
  · have hr : R ≤ ‖x‖ := le_of_not_ge (by simpa using hx)
    obtain ⟨hu,hψ⟩ := hs.outside x hr
    simp [seedMajorant,hx,hout x v hu hψ]

/-- Majorant for the limiting energy density. -/
theorem SeedBounds.limit_majorant (hs : SeedBounds u ψ R L) (z : Phase) :
    ‖limitDensity u z‖ ≤ seedMajorant R L z := by
  rw [← one_mul (seedMajorant ..)]
  refine hs.majorize (fun x v hu _ => by simp [limitDensity,hu]) ?_ z
  intro x v
  have hA := velocityEnvelope_one hs.nonneg v
  have hb : |⟪v,u x⟫| ≤ velocityEnvelope L v := by
    rw [velocityEnvelope,add_mul]
    exact (hs.inner x v).trans (le_add_of_nonneg_right (by positivity))
  have hc := (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans
    (pow_le_pow_right₀ hA (by norm_num : 2 ≤ (6:ℕ)))
  rw [sq_abs] at hc
  have hM := M_pos v
  change ‖M v * (⟪v,u x⟫^2/2)‖ ≤ 1 * (velocityEnvelope L v ^ 6 * M v)
  rw [Real.norm_of_nonneg (by positivity),one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hc,sq_nonneg ⟪v,u x⟫]) hM.le

/-- Uniform majorant for the weighted first-order error. -/
theorem SeedBounds.initial_majorant (hs : SeedBounds u ψ R L)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : a ∈ parameters ε) (z : Phase) :
    ‖phaseWeight 2 (initialDeviation ε u ψ a) z‖ ≤
      20 * Real.sqrt ε * seedMajorant R L z := by
  refine hs.majorize ?_ ?_ z
  · intro x v hu hψ
    simp [phaseWeight,initialDeviation,initialDensity_outside hu hψ,hu]
  intro x v
  have h := (hs.amplitude hε hε' ha x v).weighted (bracket_sq_le_envelope hs.nonneg v)
  have hv := bracket_pos v
  have hm := M_pos v
  change ‖bracket v ^ (2:ℝ) * |initialDeviation ε u ψ a x v|‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity),deviation_eq hε,abs_mul,abs_of_pos hm,
    mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h hm.le).trans_eq (by ring)

/-- Uniform majorant for the normalized entropy error. -/
theorem SeedBounds.entropy_majorant (hs : SeedBounds u ψ R L)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : a ∈ parameters ε) (z : Phase) :
    ‖entropyGap ε u ψ a z‖ ≤ 20 * Real.sqrt ε * seedMajorant R L z := by
  refine hs.majorize ?_ ?_ z
  · intro x v hu hψ
    simp [entropy_eq,lead,hu,hψ,corrected,scalarEntropy]
  intro x v
  have h := (hs.amplitude hε hε' ha x v).entropy
  rw [Real.norm_eq_abs,entropy_eq,abs_mul,abs_of_pos (M_pos _)]
  exact (mul_le_mul_of_nonneg_left h (M_pos v).le).trans_eq (by ring)

end BoltzmannBlowup.Fluid.Regular
