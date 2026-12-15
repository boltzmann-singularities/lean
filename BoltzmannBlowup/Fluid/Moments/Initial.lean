module

public import BoltzmannBlowup.Fluid.Moments.Continuity

/-!
# Initial moment and entropy cost of the pulse

For `eq:datum` and the choice of parameters in `sec:conclude`,
we can take the pulse sufficiently small, uniformly over the
preparation parameter, to absorb the exponential compensation.
The bound includes both the weighted phase norm of the added
density and the difference of the initial relative entropies.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

open BoltzmannBlowup.Fluid.Regular

variable {ε T V δ : ℝ} {b : Bool} {H : Gas} {F : Gas} {G : ℝ → Gas}
  {f g : Vel → Vel → ℝ}

/-- A velocity moment of the pulse on any time slice. -/
theorem pulse_moment (hH : Pulse.Bounds ε T δ b H) (t : ℝ) : Bound 2 (H t) δ :=
  ⟨(hH.smooth t).continuous.measurable, (hH.moment t).1, (hH.moment t).2⟩

/-- The exact initial moment cost of compensation, expressed as an upper bound. -/
theorem initial_difference (hH : Pulse.Bounds ε T δ b H)
    (hi : ∀ x v, f x v = g x v + Real.exp (T / ε ^ 2) * H 0 x v) :
    Bound 2 (f - g) (Real.exp (T / ε ^ 2) * δ) := by
  have he : f - g = fun x v => Real.exp (T / ε ^ 2) * H 0 x v := by
    funext x v
    rw [Pi.sub_apply, Pi.sub_apply, hi, add_sub_cancel_left]
  rw [he]
  have h := (pulse_moment hH 0).scale (Real.exp (T / ε ^ 2))
  rwa [abs_of_pos (Real.exp_pos _)] at h

/-- Uniformly over the preparation parameter, both initial errors can
be made smaller than a prescribed positive tolerance. -/
theorem gap_tolerance {κ : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (hTV : T ≤ V)
    (hG : RegularFamily ε V G) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ⦃a δ : ℝ⦄ ⦃b : Bool⦄ ⦃H : Gas⦄ ⦃f : Vel → Vel → ℝ⦄,
      a ∈ parameters ε → 0 < δ → δ ≤ δ₀ → Pulse.Bounds ε T δ b H →
      (∀ x v, f x v = G a 0 x v + Real.exp (T / ε ^ 2) * H 0 x v) →
      Bound 2 (f - G a 0) (κ) ∧ |entropy f - entropy (G a 0)| ≤ κ := by
  have h₀ : (0 : ℝ) ∈ Icc 0 V := ⟨le_rfl, hT.trans hTV⟩
  obtain ⟨B, hB, hW⟩ := regular_weighted T le_rfl hG
  obtain ⟨c, _, hc, _, hlow⟩ := hG.gaussian
  obtain ⟨D, _, hD⟩ := regular_phase hG
  let E := Real.exp (T / ε ^ 2)
  let C := 2 * B + 2 * E
  let K := logConstant c C
  have hE : 0 < E := Real.exp_pos _
  have hK : 0 < K := logConstant_pos _ _
  refine ⟨min 1 (κ / ((1 + K) * E)), by positivity, ?_⟩
  intro a δ b H f ha hδ hd hH hi
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd
  have hc₁ := (le_div_iff₀ (show 0 < (1 + K) * E by positivity)).mp hd₂
  have hm : E * δ + K * (E * δ) ≤ κ := by linarith only [hc₁]
  have hL := initial_difference hH hi
  refine ⟨hL.widen ((le_add_of_nonneg_right (by positivity)).trans hm), ?_⟩
  have h₁ (x v) : G a 0 x v ≤ f x v := by
    rw [hi]
    exact le_add_of_nonneg_right (mul_nonneg hE.le (hH.nonneg 0 x v))
  have h₂ (x v) : f x v ≤ C := by
    have hg : G a 0 x v ≤ 2 * B :=
      ((le_abs_self _).trans ((hW a ha).bound 0 h₀ x v)).trans
        ((mul_le_mul_of_nonneg_left (Gain.envelope_le_two _ _ _ _ _) hB).trans_eq (mul_comm _ _))
    have hh : H 0 x v ≤ 2 := (hH.value 0 x v).trans
      ((mul_le_mul_of_nonneg_left ((Gain.narrow_le_envelope _ _ _ _ _).trans
        (Gain.envelope_le_two _ _ _ _ _)) hδ.le).trans (mul_le_of_le_one_left zero_le_two hd₁))
    rw [hi]
    exact add_le_add hg ((mul_le_mul_of_nonneg_left hh hE.le).trans_eq (mul_comm _ _))
  have hp := hG.positive a ha 0 h₀
  have hpf (x v) := (hp x v).trans_le (h₁ x v)
  have hlf (x v) : |logRatio v (f x v)| ≤ K * bracket v ^ (2 : ℝ) :=
    log_bound_thermal hc ((hlow a ha 0 h₀ x v).1.trans (h₁ x v)) (h₂ x v)
  have hlg (x v) : |logRatio v (G a 0 x v)| ≤ K * bracket v ^ (2 : ℝ) :=
    log_bound_thermal hc (hlow a ha 0 h₀ x v).1 ((h₁ x v).trans (h₂ x v))
  have hg := hD a ha 0 h₀
  have hf := hL.add hg
  rw [sub_add_sub_cancel] at hf
  exact (entropy_difference hL hK.le (entropy_int hf hpf hlf) (entropy_int hg hp hlg)
    hpf hp hlf hlg).trans ((le_add_of_nonneg_left (mul_nonneg hE.le hδ.le)).trans hm)

/-- Uniformly over the preparation parameter, both initial errors can
be made at most the fourth power of the Knudsen number. -/
theorem gap_small (hε : 0 < ε) (hT : 0 ≤ T) (hTV : T ≤ V)
    (hG : RegularFamily ε V G) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ⦃a δ : ℝ⦄ ⦃b : Bool⦄ ⦃H : Gas⦄ ⦃f : Vel → Vel → ℝ⦄,
      a ∈ parameters ε → 0 < δ → δ ≤ δ₀ → Pulse.Bounds ε T δ b H →
      (∀ x v, f x v = G a 0 x v + Real.exp (T / ε ^ 2) * H 0 x v) →
      Bound 2 (f - G a 0) (ε ^ 4) ∧ |entropy f - entropy (G a 0)| ≤ ε ^ 4 := by
  exact gap_tolerance (by positivity) hT hTV hG

end BoltzmannBlowup.Fluid.Moments
