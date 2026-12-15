module

public import BoltzmannBlowup.Torus.Regularity.Input
public import BoltzmannBlowup.Torus.Regularity.CarlemanCauchy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The core estimate of §3.2: derivatives of the distant gain

The gain is truncated smoothly in the relative velocity `q = w - v`:
`gainRegCut n q = χ(|q|/(n+1))` with `χ = 1` on `[0,1]`, `χ = 0` on `[2,∞)`
smooth, and `gainRegTrunc g n` is `Q⁺(g,g)` with the factor `gainRegCut n (w - v)`.

The analytic core of (3.2) (`eq:dergain`) is `gainReg_core_cauchy`: for a
phase-regular gas with jets bounded by `M` on `[0,S]`, `S < 1`, the phase
derivatives of order `≤ 8` of the truncations are uniformly Cauchy on
`[0,S] × B_r`, with the quantitative modulus `C_{S,r} M² ℓ(n)`, `ℓ(n) → 0`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

/-- The smooth truncation `χ(|q|/(n+1))` of the relative velocity, with
`χ(s) = smoothTransition (2 - s)`: equal to one for `|q| ≤ n+1` and to zero
for `|q| ≥ 2(n+1)`. -/
def gainRegCut (n : ℕ) (q : Vel) : ℝ := Real.smoothTransition (2 - ‖q‖ / ((n : ℝ) + 1))

/-- The truncation is between zero and one. -/
theorem gainRegCut_mem (n : ℕ) (q : Vel) : 0 ≤ gainRegCut n q ∧ gainRegCut n q ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The truncation is one for `|q| ≤ n + 1`. -/
theorem gainRegCut_eq_one {n : ℕ} {q : Vel} (hq : ‖q‖ ≤ (n : ℝ) + 1) : gainRegCut n q = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have : ‖q‖ / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr hq
  linarith

/-- The truncation vanishes for `|q| ≥ 2(n + 1)`. -/
theorem gainRegCut_eq_zero {n : ℕ} {q : Vel} (hq : 2 * ((n : ℝ) + 1) ≤ ‖q‖) : gainRegCut n q = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have : 2 ≤ ‖q‖ / ((n : ℝ) + 1) := (le_div_iff₀ hn).mpr hq
  linarith

/-- The truncation is continuous. -/
theorem gainRegCut_continuous (n : ℕ) : Continuous (gainRegCut n) := by
  unfold gainRegCut
  exact Real.smoothTransition.continuous.comp (by fun_prop)

/-- The gain `Q⁺(g,g)` smoothly truncated in the relative velocity `w - v`. -/
def gainRegTrunc (g : Gas) (n : ℕ) (t : ℝ) (z : Vel × Vel) : ℝ :=
  ∫ p, gainRegCut n (p.1 - z.2) * gainTerm κ (g t z.1) (g t z.1) z.2 p ∂collisionMeasure

/-- The derivative tail estimate of §3.2 (`eq:dergain`, last paragraph).
For `S < 1` and `r ≥ 0` there are `C` and a modulus `ℓ → 0` such that for
every phase-regular gas `g` with `jetNorm g ≤ M` on `[0,S]`, all `m ≥ n`,
`t ∈ [0,S]`, `|(x,v)| ≤ r` and orders `j ≤ 8`,
`‖D^j (gainRegTrunc g m t) - D^j (gainRegTrunc g n t)‖ ≤ C M² ℓ(n)`.
Proof idea: `gainRegTrunc g m - gainRegTrunc g n` is the gain with the smooth
cutoff `ψ = χ_m - χ_n`, supported in `|w - v| ≥ n + 1` with derivatives
bounded uniformly in `m, n`. Write `∂_x = τ⁻¹(∇_v - Z)`; `Z` acts by the
product rule at fixed relative velocity. In Carleman's representation
(`eq:carl`), after a smooth partition interchanging the two offsets so that
the outgoing `u = v + z` is the faster one, differentiate in `v` with `u`
fixed (local orthonormal frames on `(u - v)^⊥`, partition of unity on the
sphere, `|∇_v^j y| ≲ |y| |u - v|^{-j}`): only the slower input at `p = v + y`
and the kernel and cutoff are differentiated, and `∇_v = Z + τ∇_x` there
costs `C_S D(⟨p⟩)^m M W_*(p)`. The plane estimates for `W_*` (`eq:count`
with `δ = 4/3`, `K ≤ C_S` since `τ ≥ 1 - S`) and the potential estimate give
the dyadic tail `C_S M² ∑_{L₀ ≳ n} L₀^{-7/3}(V^{-2} D(V)^m + ∑_{R ≲ L₀}
R^{-10/3} D_R^m)`, which tends to zero as `n → ∞` since
`∑_R R^{-17/3} D_R^m` converges for `2m < 17`. -/
theorem gainReg_core_cauchy : ∀ S < 1, ∀ r : ℝ, ∃ C : ℝ, ∃ ℓ : ℕ → ℝ, 0 ≤ C ∧
    Tendsto ℓ atTop (𝓝 0) ∧ ∀ g : Gas, PhaseRegular g → ∀ M : ℝ, 0 ≤ M →
      (∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M) → ∀ n m : ℕ, n ≤ m →
      ∀ t ∈ Icc 0 S, ∀ z : Vel × Vel, ‖z‖ ≤ r → ∀ j ≤ 8,
        ‖iteratedFDeriv ℝ j (gainRegTrunc g m t) z - iteratedFDeriv ℝ j (gainRegTrunc g n t) z‖ ≤
          C * M ^ 2 * ℓ n := by
  intro S hS r
  obtain ⟨C, ℓ, hC, hℓ, h⟩ := carleman_core S hS r
  refine ⟨C, ℓ, hC, hℓ, fun g hg M hM0 hM n m hnm t ht z hz j hj => ?_⟩
  have hc : ∀ t ∈ Icc 0 S, ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2) :=
    fun t ht => hg.1 t ⟨ht.1, ht.2.trans_lt hS⟩
  have e : ∀ k, gainRegTrunc g k t = carlemanTrunc g k t := fun _ => rfl
  rw [e m, e n]
  exact h g hc M hM0 hM n m hnm t ht z hz j hj

end BoltzmannBlowup.Torus
