module

public import BoltzmannSoft.MainTheorem
public import BoltzmannSoft.Characteristics.Threshold

/-!
# Certified numerical examples for Theorem 1

Theorem `rational_focusing` specialises `theo:main` (Theorem 1, §1.2)
to rational γ and T. The certified bound in
`safeAmplitude_le_amplitudeThreshold` uses only field operations and
comparisons. For instance, the command
`#eval BoltzmannSoft.SmallData.safeAmplitude (-1 : ℚ) 2` returns 1/786432.
The examples `global_minus_one`, `boundary_minus_two` and
`finite_minus_five_halves` give the full conclusions of (1.2)–(1.4)
at specific amplitudes for every normalised cutoff angular kernel.
-/

@[expose] public section

open Set

namespace BoltzmannSoft

/-- A computable lower bound for ε₀ in Theorem 1. -/
theorem safeAmplitude_le_amplitudeThreshold {γ : ℝ} (hγ : -3 < γ) (hneg : γ < 0) (T : ℝ) :
    0 < SmallData.safeAmplitude γ T ∧
      SmallData.safeAmplitude γ T ≤ amplitudeThreshold γ T := by
  have h := SmallData.safeAmplitude_admissible (parameters hγ hneg T .isotropic)
  change 0 < SmallData.safeAmplitude γ (max 2 T) ∧
    SmallData.safeAmplitude γ (max 2 T) ≤ amplitudeThreshold γ T at h
  rw [SmallData.safeAmplitude_max] at h
  exact h

/-- Evaluate the amplitude entirely over ℚ before applying Theorem 1. -/
theorem rational_focusing {γ : ℚ} (hγ : -3 < γ) (hneg : γ < 0) (T : ℚ)
    (b : AngularKernel) :
    let k := parameters (γ := (γ : ℝ)) (by exact_mod_cast hγ) (by exact_mod_cast hneg) T b
    let d : ℝ := ↑(SmallData.safeAmplitude γ T : ℚ)
    InitialRegularity k d ∧ ∃ f, FocusingSolution k d f := by
  have h := safeAmplitude_le_amplitudeThreshold (γ := (γ : ℝ))
    (by exact_mod_cast hγ) (by exact_mod_cast hneg) T
  rw [← SmallData.safeAmplitude_cast] at h
  exact finite_time_focusing _ h.1 h.2

namespace Examples

/-- The γ = −1 example has global time and integral spatial threshold. -/
theorem global_minus_one (b : AngularKernel) :
    let k := parameters (γ := -1) (by norm_num) (by norm_num) 2 b
    let d : ℝ := 1 / 786432
    solutionTimes k = Ici 0 ∧
      degree k = 2 ∧ widthExponent k = 1 ∧ sobolevIndex k = 2 ∧
      spatialIndex k = 2 ∧ differenceOrder k = 3 ∧
      InitialRegularity k d ∧ ∃ f, FocusingSolution k d f := by
  intro k d
  refine ⟨solutionTimes_eq_Ici (by norm_num [k, parameters]), ?_, ?_, ?_, ?_, ?_,
    finite_time_focusing k (by norm_num [d]) (SmallData.amplitude_minus_one k rfl)⟩
  all_goals norm_num [degree, widthExponent, sobolevIndex, spatialIndex, differenceOrder,
    k, parameters]

/-- At the time-integrability boundary γ = −2, the construction crosses
the singular time and reaches time two. -/
theorem boundary_minus_two (b : AngularKernel) :
    let k := parameters (γ := -2) (by norm_num) (by norm_num) 2 b
    let d : ℝ := 1 / 2359296
    solutionTimes k = Icc 0 2 ∧
      degree k = 1 ∧ widthExponent k = 4 / 3 ∧ sobolevIndex k = 9 / 8 ∧
      spatialIndex k = 7 / 4 ∧ differenceOrder k = 2 ∧
      InitialRegularity k d ∧ ∃ f, FocusingSolution k d f := by
  intro k d
  have hT : k.T = 2 := by norm_num [k, parameters]
  refine ⟨(solutionTimes_eq_Icc (k := k) le_rfl).trans (by rw [hT]), ?_, ?_, ?_, ?_, ?_,
    finite_time_focusing k (by norm_num [d]) (SmallData.amplitude_minus_two_at_two k rfl hT)⟩
  all_goals norm_num [degree, widthExponent, sobolevIndex, spatialIndex, differenceOrder,
    k, parameters]
  exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩

/-- An example strictly below the boundary, evaluated using the
rational formula and requiring no estimates specific to this exponent. -/
theorem finite_minus_five_halves (b : AngularKernel) :
    let k := parameters (γ := -5 / 2) (by norm_num) (by norm_num) 2 b
    let d : ℝ := 5 / 22020096
    solutionTimes k = Icc 0 2 ∧
      InitialRegularity k d ∧ ∃ f, FocusingSolution k d f := by
  intro k d
  have hT : k.T = 2 := by norm_num [k, parameters]
  refine ⟨(solutionTimes_eq_Icc (k := k) (by norm_num [k, parameters])).trans
    (by rw [hT]), ?_⟩
  have h := rational_focusing (γ := -5 / 2) (by norm_num) (by norm_num) 2 b
  norm_num [SmallData.safeAmplitude, SmallData.safeCost, k, d] at h ⊢
  exact h

end Examples

end BoltzmannSoft
