module

public import BoltzmannBlowup.Fluid.Current.InitialStrong

/-!
# Initial energy matching for the unprojected current

The initial velocity in Remark 4, `sec:conclude`, can be identified
directly in the original current variable. Parts (i) and (ii) of
`th:main` give the full, unprojected L² convergence. The main
statements are `PreparedFamily.initial_current` and
`GlobalFamily.initial_current`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

open Expansion

variable {e : ℕ → ℝ} {F G : ℕ → Gas} {T : ℝ} {u : Field}

private theorem first_order_momentum (w : Vel) :
    (∫ v, (M v * ⟪v,w⟫) • v) = w ∧ Integrable (fun v => (M v * ⟪v,w⟫) • v) := by
  have h (v : Vel) : lead w 0 v * M v = M v * ⟪v,w⟫ := by simp [lead, mul_comm]
  simpa only [h] using And.intro (integral_lead_smul w 0) (integrable_lead_smul w 0)

/-- Moment formula for the weighted phase preparation in part (i). -/
theorem current_initial_eq {H : Gas} (x : Vel)
    (hf : Integrable (fun v => H 0 x v • v)) (ε : ℝ) (u : Field) :
    current ε H 0 x - u 0 x =
      ∫ v, Regular.initialError ε u H x v • v := by
  have hi := ((hf.sub Expansion.integrable_M_smul).smul ε⁻¹)
  obtain ⟨he,hj⟩ := first_order_momentum (u 0 x)
  simp only [Regular.initialError, sub_smul, mul_smul ε⁻¹]
  have hk : Integrable (fun v => ε⁻¹ • (H 0 x v • v - M v • v)) := hi
  rw [integral_sub hk hj, he, integral_smul, integral_sub hf integrable_M_smul,
    integral_M_smul, sub_zero]
  rfl

/-- The initial full current discrepancy is globally integrable in
space, with its L¹ norm bounded by the weighted phase error. -/
theorem PreparedFamily.current_initial_integrable (hp : PreparedFamily e T u F)
    (hT : 0 < T) (hu : NS T u) (n : ℕ) :
    Integrable (current (e n) (F n) 0 - u 0) ∧
      (∫ x, ‖current (e n) (F n) 0 x - u 0 x‖) ≤
        phaseNorm 2 (Regular.initialError (e n) u (F n)) := by
  have hs : Continuous (Function.uncurry (F n 0)) := (hp.initial n).smooth.continuous
  have hm : StronglyMeasurable (current (e n) (F n) 0) :=
    ((hs.smul continuous_snd).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Vel))).const_smul ((e n)⁻¹)
  have hc : AEStronglyMeasurable (current (e n) (F n) 0 - u 0) volume :=
    (hm.sub (Parabolic.initial hT hu).1.stronglyMeasurable).aestronglyMeasurable
  have hi := hp.integrable n
  have hd : ∀ᵐ x ∂volume, ‖(current (e n) (F n) 0 - u 0) x‖ ≤
      ∫ v, phaseWeight 2 (Regular.initialError (e n) u (F n)) (x,v) := by
    filter_upwards [hi.prod_right_ae] with x hx
    have hf := ((hp.solution n).collision 0 ⟨le_rfl, hT⟩ x).2.1
    rw [Pi.sub_apply, current_initial_eq x hf]
    refine norm_integral_le_of_norm_le hx (.of_forall fun v => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm, phaseWeight, Real.rpow_two, bracket_sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (‖v‖-1)])
      (abs_nonneg _)
  have hv := hi.integral_prod_left.mono' hc hd
  refine ⟨hv, ?_⟩
  change _ ≤ ∫ z, phaseWeight 2 (Regular.initialError (e n) u (F n)) z ∂volume.prod volume
  rw [integral_prod _ hi]
  exact integral_mono_ae hv.norm hi.integral_prod_left hd

/-- At every Knudsen number the initial current discrepancy of a
matching family lies in L², without discarding any initial indices. -/
theorem PreparedFamily.initial_current_mem (hp : PreparedFamily e T u F)
    (hT : 0 < T) (hu : NS T u) {w : Field} (n : ℕ)
    (hm : Matches (e n) T w (F n)) :
    MemLp (current (e n) (F n) 0 - u 0) 2 volume := by
  let d := current (e n) (F n) 0 - u 0
  have ht : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hi : Integrable d := (hp.current_initial_integrable hT hu n).1
  have h₆ : MemLp d 6 volume := ((hm.mem _ ht).sub (hu.memX ht)).2.1
  have hg : Integrable (fun x => ‖d x‖ ^ 6) := by
    simpa using h₆.integrable_norm_rpow (by norm_num) (by norm_num)
  refine (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr ?_
  refine (hi.norm.add hg).mono' (hi.aestronglyMeasurable.norm.pow 2) (.of_forall fun x => ?_)
  simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  rcases le_total ‖d x‖ 1 with h | h
  · exact (sq_le (norm_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h (by decide : 2 ≤ 6)).trans
      (le_add_of_nonneg_left (norm_nonneg _))

/-- The weighted initial approximation and uniform macroscopic
convergence imply strong L² convergence of the original current. -/
theorem PreparedFamily.initial_current (hp : PreparedFamily e T u F)
    (hT : 0 < T) (hu : NS T u) :
    (∀ᶠ n in atTop, MemLp (current (e n) (F n) 0 - u 0) 2 volume) ∧
      Tendsto (fun n => ∫ x, ‖current (e n) (F n) 0 x - u 0 x‖^2) atTop (𝓝 0) := by
  have h₁ : ∀ᶠ n in atTop, MemLp (current (e n) (F n) 0 - u 0) 2 volume ∧
      (∫ x, ‖current (e n) (F n) 0 x - u 0 x‖^2) ≤
        phaseNorm 2 (Regular.initialError (e n) u (F n)) := by
    filter_upwards [hp.convergence 0 hT 1 zero_lt_one] with n hn
    obtain ⟨hi, he⟩ := hp.current_initial_integrable hT hu n
    let d := current (e n) (F n) 0 - u 0
    have hb (x) : ‖d x‖^2 ≤ ‖d x‖ :=
      sq_le (norm_nonneg _) (hn 0 ⟨le_rfl, le_rfl⟩ x).2
    have hd : Integrable (fun x => ‖d x‖^2) := by
      refine hi.norm.mono' (hi.aestronglyMeasurable.norm.pow 2) (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hb x
    exact ⟨(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hd,
      (integral_mono hd hi.norm hb).trans he⟩
  refine ⟨h₁.mono fun _ h => h.1, squeeze_zero' ?_ (h₁.mono fun _ h => h.2) hp.preparation⟩
  exact .of_forall fun _ => integral_nonneg fun _ => sq_nonneg _

/-- Global continuations inherit the strong unprojected initial current limit. -/
theorem GlobalFamily.initial_current (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) :
    Tendsto (fun n => ∫ x, ‖current (e n) (G n) 0 x - u 0 x‖^2) atTop (𝓝 0) := by
  simpa only [current, hF.initial hT] using (hF.prepared.initial_current hT hu).2

end BoltzmannBlowup.Fluid
