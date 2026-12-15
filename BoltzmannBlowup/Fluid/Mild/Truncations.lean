module

public import BoltzmannBlowup.Fluid.Mild.Dependence
public import BoltzmannBlowup.Fluid.Mild.Faster

/-!
# Truncated data and polynomial propagation

Section 5, `eq:data` and `eq:control`. For every sufficiently small
pulse the finite truncations give a sequence of solutions converging
in the transported norm. All polynomial powers propagate for each
fixed truncation. Their constants here are allowed to depend on its
index.
The main declarations are `finite_power` and `perturb_truncations`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Fluid.Regular (parameters)

namespace BoltzmannBlowup.Fluid.Mild

variable {ε T U B c δ a : ℝ} {G : ℝ → Gas} {H F : Gas} {bounded : Bool}

/-- Every continuous compactly supported initial pulse has arbitrary
polynomial velocity decay. -/
theorem compact_initial_power (hh : Pulse.Bounds ε T δ bounded H)
    (hc : HasCompactSupport (Function.uncurry (H 0))) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x v, bracket v ^ m * |H 0 x v| ≤ D := by
  let P := fun z : Phase => bracket z.2 ^ m * |H 0 z.1 z.2|
  have hp : Continuous P := ((bracket_contDiff.continuous.comp continuous_snd).pow m).mul
    (hh.smooth 0).continuous.abs
  have hk : IsCompact (tsupport (Function.uncurry (H 0))) := hc
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),fun x v => ?_⟩
  by_cases hz : (x,v) ∈ tsupport (Function.uncurry (H 0))
  · exact (le_abs_self _).trans ((hD (x,v) hz).trans (le_max_right _ _))
  · have he : H 0 x v = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry (H 0)) hz
    rw [he,abs_zero,mul_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- For finite pulses the compensated initial value decays with all
polynomial powers in velocity. -/
theorem initial_power (hu : 0 ≤ U) (hg : Regular.RegularFamily ε U G)
    (ha : a ∈ parameters ε) (hh : Pulse.Bounds ε T δ bounded H)
    (hc : HasCompactSupport (Function.uncurry (H 0)))
    (hi : Initial ε T (G a) H F) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x v, |F 0 x v| ≤ D * bracket v ^ (-(m : ℝ)) := by
  obtain ⟨A,hA,ha'⟩ := hg.velocity 0 m
  obtain ⟨C,hC,hc'⟩ := compact_initial_power hh hc m
  refine ⟨A + Real.exp (T / ε ^ 2) * C,by positivity,fun x v => ?_⟩
  have hv := bracket_pos v
  have he := ha' a ha 0 ⟨le_rfl,hu⟩ (x,v)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at he
  rw [Real.rpow_neg hv.le,Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    hi,mul_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add,abs_mul,abs_of_pos (Real.exp_pos _),mul_left_comm _ (Real.exp _)]
  exact add_le_add he (mul_le_mul_of_nonneg_left (hc' x v) (Real.exp_pos _).le)

/-- Every polynomial power propagates for the perturbed solution with
compactly supported initial pulse. -/
theorem finite_power (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hg : Regular.RegularFamily ε U G) (ha : a ∈ parameters ε) (hB : 0 < B)
    (hh : Pulse.Bounds ε T δ bounded H) (hc : HasCompactSupport (Function.uncurry (H 0)))
    (hf : Perturbation ε T U B c δ bounded (G a) H F) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ D * bracket v ^ (-(m : ℝ)) := by
  obtain ⟨A,hA,hi⟩ := initial_power (hT.le.trans hTU) hg ha hh hc hf.initial (m + 2)
  obtain ⟨C,hC,h⟩ := polynomial_propagation hε hT.le hU hB.le
    (show (1 : ℝ) < ((m+2 : ℕ) : ℝ) by norm_cast; omega)
  refine ⟨C * A, by positivity, fun t ht x v => (h hA.le hf.toSolution hi t ht x v).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (decay_mono (by norm_cast; omega) v) (by positivity)

/-- A solution together with true solutions for all the compactly supported
pulse truncations, uniform bounds and convergence, and the individual
polynomial estimates of each truncation. -/
theorem perturb_truncations (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hg : Regular.RegularFamily ε U G) :
    ∃ B c δ₀ : ℝ, 0 < B ∧ 0 < c ∧ 0 < δ₀ ∧ ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ →
      ∀ {u : Field} {bounded : Bool} {H : Gas}, Pulse.Output ε T u bounded δ H →
      ∀ a ∈ parameters ε, ∃ (F : Gas) (J P : ℕ → Gas),
        Perturbation ε T U B c δ bounded (G a) H F ∧
        (∀ j, Pulse.Bounds ε T δ bounded (J j)) ∧
        (∀ j, HasCompactSupport (Function.uncurry (J j 0))) ∧
        (∀ j, Perturbation ε T U B c δ bounded (G a) (J j) (P j)) ∧
        Converges atTop U (envelope ε T) P F ∧
        ∀ j (m : ℕ), ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc 0 U, ∀ x v,
          |P j t x v| ≤ D * bracket v ^ (-(m : ℝ)) := by
  obtain ⟨B,c,δ₀,hB,hc,hδ₀,hp⟩ := perturb hε hT hTU hU hg
  refine ⟨B,c,δ₀,hB,hc,hδ₀,?_⟩
  intro δ hδ hs u bounded H hh a ha
  obtain ⟨F,hf⟩ := hp hδ hs hh.toBounds a ha
  obtain ⟨J,hj,hj',hmono,hlim,_⟩ := hh.truncations
  choose P hP using (fun j => hp hδ hs (hj j) a ha)
  refine ⟨F,J,P,hf,hj,hj',hP,?_,fun j => finite_power hε hT hTU hU hg ha hB
    (hj _) (hj' _) (hP j)⟩
  exact truncations_converge hε hT hU hB hf hP (fun j x v => (hmono j 0 x v).2)
    (fun η hη => (hlim η hη).mono (fun _ h => h 0))

end BoltzmannBlowup.Fluid.Mild
