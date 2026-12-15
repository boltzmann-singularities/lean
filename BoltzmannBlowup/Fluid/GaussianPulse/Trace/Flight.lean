module

public import BoltzmannBlowup.Fluid.Mild.Positive
public import BoltzmannBlowup.Fluid.Mild.Stability

/-!
# From the mild equation and selected initial data to central bounds

In `eq:datum`, use the integrating factor directly to keep a positive
fraction of the free term. The integral of the gain costs only the
broad velocity power in `eq:gain`. This argument applies even after
the intermediate perturbation estimates have been discarded.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse

open Mild Gain

variable {ε T U C B a : ℝ} {H F : Gas} {G : ℝ → Gas}

/-- A mild solution with the prescribed data has a nonnegative free
component and a velocity-decaying upper error. -/
structure Comparison (T : ℝ) (H F : Gas) : Prop where
  /-- Uniform lower bound from the attenuation factor. -/
  lower : ∃ c > (0:ℝ), ∀ t ∈ Icc 0 T, ∀ v, c * H t 0 v ≤ F t 0 v
  /-- Upper error from the regular initial gas and integrated gain. -/
  upper : ∃ A > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ t ∈ Icc 0 T, ∀ v,
    F t 0 v ≤ K * bracket v ^ (-(9/2:ℝ)) + A * H t 0 v

private theorem background_decay (hG : Regular.RegularFamily ε U G)
    (ha : a ∈ Regular.parameters ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 U, ∀ x v,
      G a t x v ≤ K * bracket v ^ (-(9/2:ℝ)) := by
  obtain ⟨K,hK,h⟩ := hG.velocity 0 5
  refine ⟨K,hK,fun t ht x v => ?_⟩
  have he : |G a t x v| ≤ K * bracket v ^ (-(5 : ℝ)) := by
    rw [Real.rpow_neg (bracket_pos _).le,Real.rpow_ofNat,
      le_mul_inv_iff₀ (pow_pos (bracket_pos v) _),mul_comm]
    simpa using h a ha t ht (x,v)
  exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_left
    (decay_mono (by norm_num : (9:ℝ)/2 ≤ 5) v) hK))

private theorem source_le (h : KernelBounds ε T U C) (hB : 0 ≤ B)
    (hf : Solution ε T U B F) (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v)
    {s : ℝ} (hs : s ∈ regularTimes T U) (x v : Vel) :
    Q (F s x) (F s x) v ≤ B * B * (C * timeWeight T s * bracket v ^ (-(9/2:ℝ))) := by
  rw [Q_self,← neg_div]
  have hm : 0 ≤ mass (F s x) := integral_nonneg (fun v => (hp _ hs.1 _ v).le)
  have he := sub_le_self (Qplus (F s x) (F s x) v)
    (mul_nonneg (hp _ hs.1 x v).le hm)
  exact he.trans ((le_abs_self _).trans (h.plus hB hB hf.weighted hf.weighted hs x v).abs_le)

/-- The total positive increment on each flight has the same velocity
decay as the time-integrated gain, independently of the choice of pulse. -/
theorem increment_bound (h : KernelBounds ε T U C) (hB : 0 ≤ B)
    (hf : Solution ε T U B F) (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v) :
    ∃ D ≥ (0:ℝ), ∀ t ∈ Icc 0 U, ∀ x v,
      F t x v ≤ F 0 (freeX ε (-t) x v) v + D * bracket v ^ (-(9/2:ℝ)) := by
  let L := (ε ^ 2)⁻¹ * (B * B * C)
  have hC := h.pos
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L * ∫ s in Icc 0 U, timeWeight T s,
    mul_nonneg hL (integral_nonneg (timeWeight_nonneg _)),?_⟩
  intro t ht x v
  let y := freeX ε (-t) x v
  have he := hf.mild t ht y v
  rw [show freeX ε t y v = x by unfold y; rw [freeX_add,add_neg_cancel,freeX_zero]] at he
  rw [he]
  refine add_le_add_right ?_ _
  have hu := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have hd := (integrableOn_timeWeight T 0 t).const_mul (L * bracket v ^ (-(9/2:ℝ)))
  refine (integral_mono_ae ((hf.integrable y v).mono_set hu) hd ?_).trans ?_
  · filter_upwards [ae_regularTimes T t] with s hs
    have hx := source_le h hB hf hp (s := s) ⟨hu hs.1,hs.2⟩ (freeX ε s y v) v
    exact (mul_le_mul_of_nonneg_left hx
      (show 0 ≤ (ε ^ 2)⁻¹ by positivity)).trans_eq (by unfold L;ring)
  · rw [integral_const_mul]
    have hm := setIntegral_mono_set (integrableOn_timeWeight T 0 U)
      (ae_of_all _ (timeWeight_nonneg _)) (ae_of_all _ hu)
    rw [mul_right_comm L]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hL)
      (Real.rpow_nonneg (bracket_pos v).le _)

/-- The comparisons hold for the specific solution selected on a
diagonal stage. No smallness or extra perturbation estimate is
required beyond its mild solution bound and its initial data. -/
theorem compare_on {V : ℝ} (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U)
    (hV : V ≤ U) (hV' : V ≤ T+1)
    (hG : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hB : 0 ≤ B) (hf : Solution ε T U B F)
    (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v)
    (hH : ∀ t x v, H t x v = H 0 (freeX ε (-t) x v) v)
    (hi : Initial ε T (G a) H F) : Comparison V H F := by
  obtain ⟨C,h⟩ := kernel_bounds hε hT.le hV'
  have hf' := hf.restrict hV
  have hp' := fun t (ht : t ∈ Icc 0 V) => hp t ⟨ht.1,ht.2.trans hV⟩
  have h₀ : (0:ℝ) ∈ Icc 0 U := ⟨le_rfl,hT.le.trans hU⟩
  constructor
  · have hx := factorLimit_pos ε T V B C
    refine ⟨Real.exp (T/ε^2) / factorLimit ε T V B C,div_pos (Real.exp_pos _) hx,?_⟩
    intro t ht v
    have hl := h.initial_le hε hT.le hB hf'.weighted (hf'.modified_flow hp') ht 0 v
    rw [hi,← hH t] at hl
    rw [div_mul_eq_mul_div,div_le_iff₀ hx]
    exact ((le_add_of_nonneg_left (hG.positive a ha 0 h₀ _ _).le).trans hl).trans
      (mul_le_mul_of_nonneg_left (h.factor_le hε hB hf'.weighted ht _ _)
        (hp' t ht _ _).le)
  · obtain ⟨D,hD,hd⟩ := increment_bound h hB hf' hp'
    obtain ⟨K,hK,hk⟩ := background_decay hG ha
    refine ⟨_,Real.exp_pos (T/ε^2),K+D,add_nonneg hK hD,?_⟩
    intro t ht v
    have hu := hd t ht 0 v
    rw [hi,← hH t] at hu
    rw [add_mul,add_right_comm]
    exact hu.trans (add_le_add_left (add_le_add_left (hk 0 h₀ _ _) _) _)

/-- Comparison up to the focusing time. -/
theorem compare_initial (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U)
    (hG : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hB : 0 ≤ B) (hf : Solution ε T U B F)
    (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v)
    (hH : ∀ t x v, H t x v = H 0 (freeX ε (-t) x v) v)
    (hi : Initial ε T (G a) H F) : Comparison T H F :=
  compare_on hε hT hU hU (by linarith) hG ha hB hf hp hH hi

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
