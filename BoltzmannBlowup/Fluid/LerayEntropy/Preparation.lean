module

public import BoltzmannBlowup.Fluid.LerayEntropy.FluidLimit
public import BoltzmannBlowup.Fluid.Current.Identification
public import BoltzmannBlowup.Fluid.Current.Representative

/-!
# Energy matching and the global fluid trajectory

The initial entropy and velocity tests in Remark 4 of `sec:conclude`
are inherited on every subsequence. This identifies the initial
trace of the global weak flow. Choosing the weakly continuous
representative recovers the prescribed velocity at every time
strictly before the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

open LerayEntropy

variable {T : ℝ} {e : ℕ → ℝ} {F G : ℕ → Gas} {σ : ℕ → ℕ} {u : Field}
    {h : Gas} {q : Rate}

/-- Scaled initial entropy for the family along an arbitrary sequence tending to infinity. -/
theorem GlobalFamily.energy_matching (ha : GlobalFamily e T u F G) (hT : 0 < T)
    (hσ : Tendsto σ atTop atTop) :
    Tendsto (initialScale (e ∘ σ) (G ∘ σ)) atTop
      (𝓝 ((1/2:ℝ) * ∫ x, ‖u 0 x‖ ^ 2)) := by
  have he := (ha.entropy hT).comp hσ
  simp only [← div_eq_inv_mul] at he
  rw [one_div,← div_eq_inv_mul]
  exact he

/-- Initial momentum against each smooth compactly supported vector field. -/
theorem GlobalFamily.test_matching (ha : GlobalFamily e T u F G) (hT : 0 < T)
    (hu : NS T u) (hσ : Tendsto σ atTop atTop) :
    Dynamic.Initial (e ∘ σ) (G ∘ σ) (u 0) := by
  intro W hw
  have he (j : Fin 3) := (ha.initial_momentum hT hu (hw j).smooth.continuous
    (hw j).compact j).comp hσ
  simp only [Dynamic.pairingAt,velocity_apply,Function.comp_apply,
    mul_comm _ (W _ _)]
  exact tendsto_finsetSum _ fun j _ => he j

/-- Every accumulation point has a global Leray representative, equal to the prescribed
Navier–Stokes velocity on all of the classical interval. -/
theorem GlobalFamily.leray_subseq (ha : GlobalFamily e T u F G) (hT : 0 < T)
    (hu : NS T u) (hσ : StrictMono σ)
    (hc : Convergence (e ∘ σ) (G ∘ σ) h q) :
    ∃ w A, LerayRepresentative (velocity h) w A u T := by
  obtain ⟨_,_,hf⟩ := ha.family hT
  obtain ⟨hs,hp⟩ := Parabolic.initial hT hu
  obtain ⟨A,hA⟩ := hc.weak_flow (hf.subseq hσ) (ha.test_matching hT hu hσ.tendsto_atTop)
    (hs.memLp_of_hasCompactSupport hp) (ha.energy_matching hT hσ.tendsto_atTop)
  obtain ⟨w,hw⟩ := hA.representative hT hu (ha.identification_subseq hT hu hσ.tendsto_atTop hc)
  exact ⟨w,A,hw⟩

/-- Existence of a common subsequence for both square-root unknowns and the
weakly continuous fluid trajectory. -/
theorem GlobalFamily.leray (ha : GlobalFamily e T u F G) (hT : 0 < T)
    (hu : NS T u) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ h q w A,
      Convergence (e ∘ σ) (G ∘ σ) h q ∧ LerayRepresentative (velocity h) w A u T := by
  obtain ⟨_,_,hf⟩ := ha.family hT
  obtain ⟨σ,hσ,h,q,hc⟩ := hf.compact
  obtain ⟨w,A,hw⟩ := ha.leray_subseq hT hu hσ hc
  exact ⟨σ,hσ,h,q,w,A,hc,hw⟩
end BoltzmannBlowup.Fluid
