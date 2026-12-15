module

public import BoltzmannBlowup.Fluid.Mild.Upgrade

/-!
# The spatial remainder bound

Section 5, `eq:control`. We apply the first gain bound of Section 4 to
the difference weighted by the sum of the narrow and broad profiles.
The resulting estimate for the entire remainder retains the broad
spatial decay, uniformly through the focusing slice.
The main declarations are `spatial_pair` and `spatial_estimates`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one)

namespace BoltzmannBlowup.Fluid.Mild

variable {ε T U B K L C c : ℝ} {W P R : Gas}

/-- Combine the forcing estimate and the upgraded difference equation
into estimates uniform over all perturbation sizes. -/
theorem PairBounds.estimates (h : PairBounds T U K W P R) (k : KernelBounds ε T U C)
    (hε : 0 < ε) (hT : 0 ≤ T) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hw : FlightWeight ε U L W) (hr : FlightWeight ε U L R)
    (hp : ∀ t x v, |P t x v| ≤ envelope ε T t x v)
    (hi : ∀ x v, narrow ε T decayP 0 x v ≤ W 0 x v) :
    ∃ D : ℝ, 0 < D ∧ ∀ {δ c : ℝ}, 0 ≤ δ → ∀ {bounded : Bool} {G H F : Gas},
      Positive ε T U B c G H F → Solution ε T U B G → Pulse.Bounds ε T δ bounded H →
      Control U P F B → Control U P G B → Control U rapid G B →
      Control U W (F - G) (D * δ) ∧ Control U R (Mild.remainder ε T G H F) (D * δ) := by
  let A := differenceMultiplier ε T U B C (K + C) L * Real.exp (T / ε ^ 2)
  let D := responseConstant ε T U L (3 * B * K)
  have hA : 0 < A := mul_pos (differenceMultiplier_pos hw.const_pos _ _ _ _ _ _) (Real.exp_pos _)
  have hK := h.pos
  have hD : 0 ≤ D := responseConstant_nonneg hr.const_pos.le (by positivity) _ _ _
  refine ⟨A + D * A, by positivity, ?_⟩
  intro δ c hδ bounded G H F hf hg hh hfp hgp hg8
  have ha : Control U W (F - G) (A * δ) := by
    unfold A
    rw [mul_assoc]
    exact h.upgrade k hT hB (by positivity) hL hw hp hf.toSolution hg hfp hgp hg8
      (hf.initial.control hh hδ hi)
  have hd := h.remainder k hε hT hB (by positivity) hr hf hg hh hfp hgp hg8 ha
  refine ⟨ha.enlarge hw.nonneg (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hδ),hd.enlarge hr.nonneg ?_⟩
  change D * (A * δ) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hδ

/-- Spatial absorption of the background times the mass of the difference. -/
theorem rapid_spatial (t : ℝ) (x v : Vel) :
    rapid t x v * bracket x ^ (-transportB) ≤ broad (9 / 2) transportB x v := by
  have hv := bracket_pos v
  have hx := bracket_pos x
  have hs : bracket ((bracket v)⁻¹ • x) ≤ bracket x := by
    simpa only [one_smul] using bracket_smul_mono (inv_nonneg.mpr hv.le)
      (inv_le_one_of_one_le₀ (bracket_one v)) x
  exact mul_le_mul (decay_mono (by norm_num : (9 : ℝ) / 2 ≤ 8) v)
    (Real.rpow_le_rpow_of_nonpos (bracket_pos _) hs (neg_nonpos.mpr transportB_pos.le))
    (by positivity) (by positivity)

/-- Spatial weights for the full difference and its forcing. -/
theorem spatial_pair (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T + 1) :
    ∃ K : ℝ, PairBounds T U K (mixed ε T decayP (9 / 2) transportB)
      (envelope ε T) (fun _ => broad (9 / 2) transportB) := by
  obtain ⟨A,hA,ha⟩ := gain_spatial hε hT
  obtain ⟨D,hD,hd⟩ := mass_spatial hε hT
  refine ⟨A + D, by positivity,measurable_mixed _ _ _ _ _,measurable_envelope _ _,
    fun _ _ _ => (broad_pos _ _ _ _).le,
    fun _ _ _ => le_add_of_nonneg_left (narrow_pos _ _ _ _ _ _).le,?_,?_⟩
  · intro t ht x v
    exact (ha t (Icc_subset_Icc le_rfl hU ht.1) ht.2 x v).enlarge
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le)
        (timeWeight_nonneg _ _)) (broad_pos _ _ _ _).le)
  · intro t ht x v
    have hm := hd t (Icc_subset_Icc le_rfl hU ht.1) ht.2 x
    have hk := timeWeight_nonneg T t
    have hv : 0 ≤ rapid t x v := Real.rpow_nonneg (bracket_pos _).le _
    refine (hm.const_mul hv).enlarge ?_
    rw [mul_left_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hk)
      (rapid_spatial t x v) (mul_nonneg hv (Real.rpow_nonneg (bracket_pos _).le _))
      (by positivity)

/-- Uniform bounds in the spatial weights, including the sharper
remainder bound in (5.3). -/
theorem spatial_estimates (hε : 0 < ε) (hT : 0 ≤ T) (hu : 0 ≤ U)
    (hU : U ≤ T + 1) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ {δ c : ℝ}, 0 ≤ δ → ∀ {bounded : Bool} {G H F : Gas},
      Positive ε T U B c G H F → Solution ε T U B G → Pulse.Bounds ε T δ bounded H →
      Control U rapid G B →
      Control U (mixed ε T decayP (9 / 2) transportB) (F - G) (D * δ) ∧
      Control U (fun _ => broad (9 / 2) transportB) (remainder ε T G H F) (D * δ) := by
  obtain ⟨C,k⟩ := kernel_bounds hε hT hU
  obtain ⟨K,h⟩ := spatial_pair hε hT hU
  have hL : 1 ≤ (1 + U / ε) ^ transportB :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) transportB_pos.le
  have hr := flight_broad hε hu transportB_pos.le (9 / 2)
  have hw : FlightWeight ε U ((1 + U / ε) ^ transportB)
      (mixed ε T decayP (9 / 2) transportB) :=
    ((flight_narrow ε T U decayP).enlarge hL).add hr
  obtain ⟨D,hD,hd⟩ := h.estimates k hε hT hB hL hw hr
    (fun _ _ _ => (abs_of_pos (Gain.envelope_pos _ _ _ _ _)).le)
    (fun _ _ => le_add_of_nonneg_right (broad_pos _ _ _ _).le)
  exact ⟨D,hD,fun hδ _ _ _ _ hf hg hh => hd hδ hf hg hh hf.bound hg.bound⟩

end BoltzmannBlowup.Fluid.Mild
