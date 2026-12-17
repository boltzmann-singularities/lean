module

public import Boltzmann.Main
public import Boltzmann.Radial.Sharpness

/-!
# Applications of the focusing estimates

The results on the first time derivative in §1 and the averaged
singularity and sharp Sobolev exponent at the end of §2 are deduced
from Theorem 1. The half-power example uses the actual choice of
the exponent p in the paper.

Equation (1.4) (`eq:blow`). See `FocusingSolution.mean_threshold` and
`FocusingTheorem.halfPower`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter
open scoped Topology ContDiff

variable {p γ s : ℝ} {N : Bool} {L : AngularLaw s N}
variable {f : Gas} {ε δ c C : ℝ} {A : ℕ → ℝ} {x v : Vel} {ψ : Vel × Vel → ℝ}

/-- The first derivative blows up exactly in the range stated in §1. -/
theorem FocusingSolution.first_derivative_iff (hf : FocusingSolution p γ s L ε δ c C A f)
    (hp : Parameters p γ s N) (hε : 0 < ε) (hc : 0 < c) (hxv : ‖x‖ + ‖v‖ ≤ δ) :
    Tendsto (fun t => timeD 1 f t x v) (𝓝[<] 1) atBot ↔ 5 < p ∧ p ≤ 3 + d γ s :=
  hf.blowup.first_derivative_iff hp hf.regular hε hc hxv

/-- Pointwise sharpness at the focus. The last continuous derivative has
no finite left derivative. -/
theorem FocusingSolution.sharp_order (hf : FocusingSolution p γ s L ε δ c C A f)
    (hp : Parameters p γ s N) (hε : 0 < ε) (hc : 0 < c) (hC : 0 ≤ C)
    (hxv : ‖x‖ + ‖v‖ ≤ δ) :
    ContinuousAt (fun t => timeD (k p γ s) f t x v) 1 ∧
      ¬ DifferentiableWithinAt ℝ (fun t => timeD (k p γ s) f t x v) (Iic 1) 1 :=
  ⟨hf.regular.continuousAt_timeD le_rfl x v, no_left_derivative_of_slope_atBot
    (hf.blowup.slope_atBot hf.smooth hf.regular (alpha_nonneg p γ s) hp.alpha_lt_one
      hε hc hC hxv)⟩

/-- Sharp weak time regularity for every averaging test, with failure
at the critical exponent. -/
theorem FocusingSolution.mean_threshold (hf : FocusingSolution p γ s L ε δ c C A f)
    (hε : 0 < ε) (hc : 0 < c) (hC : 0 ≤ C) (hψ : PhaseTest δ ψ) {q : ℝ} (hq : 1 ≤ q) :
    MemTimeSobolev (k p γ s + 1) q (phaseMean ψ f) ↔ q * alpha p γ s < 1 :=
  hf.blowup.memTimeSobolev_phaseMean_iff hf.smooth hf.regular (alpha_nonneg p γ s)
    hε hc hC hψ hq

/-- The half-power counterexample from §2, with a single smooth test
for the entire family of small amplitudes. -/
theorem FocusingTheorem.halfPower (h : FocusingTheorem) (hp : Parameters p γ s N)
    (L : AngularLaw s N) :
    ∃ ε₀ δ c C : ℝ, ∃ A : ℕ → ℝ, ∃ ψ : Vel × Vel → ℝ,
      0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧ ContDiff ℝ ∞ ψ ∧
      tsupport ψ ⊆ {z | ‖z.1‖ + ‖z.2‖ < δ} ∧ PhaseTest δ ψ ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ f : Gas,
        FocusingSolution (targetPower γ s (1 / 2)) γ s L ε δ c C A f ∧
        ¬ MemTimeSobolev (k (targetPower γ s (1 / 2)) γ s + 1) 2 (phaseMean ψ f) := by
  obtain ⟨ε₀, δ, c, C, A, hε₀, hδ, hc, hC, _, hsol⟩ :=
    h _ γ s N (hp.target (by norm_num : (0 : ℝ) ≤ 1 / 2)) L
  obtain ⟨ψ, hs, hu, hψ⟩ := exists_phaseTest hδ
  refine ⟨ε₀, δ, c, C, A, ψ, hε₀, hδ, hc, hC, hs, hu, hψ, ?_⟩
  intro ε hε
  obtain ⟨f, hf⟩ := (hsol ε hε).2
  exact ⟨f, hf, halfPower_not_memTimeSobolev hf.blowup hf.smooth hf.regular hε.1 hc hC.le hψ⟩

end Boltzmann
