module

public import BoltzmannBlowup.Torus.Construction.Slab
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Global conservative continuation

The slab solution `slabSol d` of §2 (`sec:core`) lives on `[0,2]`. Section 5
(`sec:global`) continues it to all times `t ≥ 2` with the global bounds of
Theorem 1 (`theo:main`). This file sets up the argument.

* `SlabFacts d` bundles the facts about `slabSol d` on `[0,2]` proved in
  §2–§4 that §5 takes as input: conservation, continuity, entropy, the Fourier
  bound `eq:four` (4.3) at time two, and so on.
* `StartData d M₀ f₂` lists the properties of a phase slice at time two used
  by the continuation argument, and `ContinuationFrom d C f₂ G` the properties
  of the continuation `G` on `[2,∞)`.
* `SolBetween d a b E f₀ L` is a solution on `[a,b]` with finite combined
  norm, and `LocalData` are data for the local extension.
* Two statements carry the analysis of §5: `LocalCauchyStatement`, the local
  extension by contraction in the combined norm (§5.1), and
  `APrioriStatement`, the Gronwall bounds, the bounds on the zero and non-zero
  Fourier modes and the uniform supremum bound (§5.1–§5.3).
* `cauchy_from_two` solves the Cauchy problem from time two by a recursion
  over time steps (`exists_chain`, `SolBetween.extend`,
  `continuation_of_chain`).
* `global_continuation` glues the slab solution and the continuation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Fourier variables of §4 -/

/-- The paper's Fourier transform `φ_k(η) = ∬ e^{-i(K_k·x+η·v)} g dx dv` of a
phase slice on `𝕋³ × ℝ³`, with `K_k = 2πk`. -/
def fourierSlice (g : Vel → Vel → ℝ) (k : Lattice) (η : Vel) : ℂ :=
  ∫ z, Complex.exp (-(((2 * Real.pi * ⟪lat k, z.1⟫ + ⟪η, z.2⟫ : ℝ) : ℂ)) * Complex.I) *
    (g z.1 z.2 : ℂ) ∂phase

/-- The sequence `b_k = B(⟨k⟩)` of (4.2). -/
def bB (k : Lattice) : ℝ := B (lat k)

/-- The moving-frame Fourier bound `⟨ζ⟩⁶ |φ_k(t, ζ + τ K_k)| ≤ M b_k` of (4.3) at
time `t`, written in the variable `η = ζ + τ K_k`. For `f = ε g` the paper's
bound with constant `M` on `g` is `FourierBound (M * ε) (f t) t`. -/
def FourierBound (M : ℝ) (g : Vel → Vel → ℝ) (t : ℝ) : Prop :=
  ∀ (k : Lattice) (η : Vel),
    bracket (η - (τ t * (2 * Real.pi)) • lat k) ^ 6 * ‖fourierSlice g k η‖ ≤ M * bB k

/-- The Fourier bound (4.3) at time two for the slab solutions, uniformly in the
amplitude: one constant `M₀` for all small amplitudes. -/
def FourierUniform : Prop :=
  ∃ M₀ ε' : ℝ, 0 < ε' ∧ ∀ d' ∈ Ioc 0 ε', FourierBound (M₀ * d') (slabSol d' 2) 2

/-! ### The profile -/

/-- The radial weight is dominated by the profile: `P ≤ 12 B`. -/
theorem P_le_B (v : Vel) : P v ≤ 12 * B v := by
  have hV : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  set L := Real.log (Real.exp 1 + bracket v) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    linarith [bracket_pos v]
  -- `L ≤ 12 V^{1/6}`
  have hlog : L ≤ 12 * bracket v ^ (1 / 6 : ℝ) := by
    have h1 := Real.log_le_rpow_div (x := Real.exp 1 + bracket v) (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 6)
    have h2 : Real.exp 1 + bracket v ≤ 4 * bracket v := by
      linarith [Real.exp_one_lt_three]
    have h3 : (Real.exp 1 + bracket v) ^ (1 / 6 : ℝ) ≤ (4 * bracket v) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : (4 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
      rw [show (2 : ℝ) = ((2 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) by
        rw [← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h3
    have h5 : 0 ≤ bracket v ^ (1 / 6 : ℝ) := by positivity
    calc L ≤ (Real.exp 1 + bracket v) ^ (1 / 6 : ℝ) / (1 / 6) := h1
      _ ≤ 4 ^ (1 / 6 : ℝ) * bracket v ^ (1 / 6 : ℝ) / (1 / 6) := by gcongr
      _ ≤ 12 * bracket v ^ (1 / 6 : ℝ) := by
        rw [div_eq_mul_inv]; norm_num; nlinarith
  have hL9 : L ^ (9 / 10 : ℝ) ≤ L := by
    calc L ^ (9 / 10 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  have hb := bracket_pos v
  have hP : P v = bracket v ^ (-3 : ℝ) * (bracket v ^ (1 / 6 : ℝ))⁻¹ := by
    rw [P, δ, ← Real.rpow_neg hb.le, ← Real.rpow_add hb]; norm_num
  have hB : B v = bracket v ^ (-3 : ℝ) * (L ^ (9 / 10 : ℝ))⁻¹ := by
    rw [B, profile, degree, Real.rpow_neg hb.le]
    simp [Kernel.constant, hLdef]
    ring
  rw [hP, hB]
  have h6 : 0 < bracket v ^ (1 / 6 : ℝ) := by positivity
  have h7 : 0 < L ^ (9 / 10 : ℝ) := by positivity
  have h8 : 0 < bracket v ^ (-3 : ℝ) := by positivity
  rw [← mul_assoc, mul_comm 12, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h8.le
  rw [inv_le_comm₀ h6 (by positivity), mul_inv, inv_inv]
  have := hL9.trans hlog
  linarith

/-- The transported weight is dominated by the profile: `W ≤ C B(V)` at all times,
with `C` independent of the amplitude. -/
theorem W_le_B : ∃ C : ℝ, 0 < C ∧ ∀ t x v, W t x v ≤ C * B v := by
  obtain ⟨C, hC, hH⟩ := H_le
  refine ⟨C + 12, by linarith, fun t x v => ?_⟩
  rw [W, add_mul]; exact add_le_add (hH t x v) (P_le_B v)

/-! ### The input of §5 -/

/-- The facts about the slab solution on `[0,2]` proved in §2–§4 and used in §5. -/
structure SlabFacts (d : ℝ) : Prop where
  /-- Conservation of mass, momentum and energy on `[0,2]` (§2.5). -/
  conserved : ∀ t ∈ Icc (0 : ℝ) 2, Conserved d (slabSol d) t
  /-- Joint continuity on `[0,2] × 𝕋³ × ℝ³` (§2.4, uniform limit of continuous
  iterates). -/
  continuous : ContinuousOn (fun p : ℝ × Vel × Vel => slabSol d p.1 p.2.1 p.2.2)
    (Icc 0 2 ×ˢ univ)
  /-- Absolute convergence of the entropy on `[0,2]` (§2.5). -/
  entropy : ∀ t ∈ Icc (0 : ℝ) 2,
    Integrable (fun z : Vel × Vel => slabSol d t z.1 z.2 * Real.log (slabSol d t z.1 z.2)) phase
  /-- The H-theorem on `[0,2]`, at time two (§2.5). -/
  entropy_le : (∫ z, slabSol d 2 z.1 z.2 * Real.log (slabSol d 2 z.1 z.2) ∂phase) ≤
    ∫ z, datum d z.1 z.2 * Real.log (datum d z.1 z.2) ∂phase
  /-- `|log f| ≤ C_ε V²` at time two (§2.5, from the sandwich (2.8)). -/
  log_bound : ∃ C : ℝ, ∀ x v, |Real.log (slabSol d 2 x v)| ≤ C * bracket v ^ 2
  /-- Continuity in `L¹(V² dx dv)` on `[0,2]` (§2.5). -/
  weighted : ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto (fun t => ∫ z, bracket z.2 ^ 2 *
    |slabSol d t z.1 z.2 - slabSol d t₀ z.1 z.2| ∂phase) (𝓝[Icc 0 2] t₀) (𝓝 0)
  /-- `f ≤ C ε B(V)` on `[0,2]` (from `f ≤ 2εW` and `W ≲ B`). -/
  profile : ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, slabSol d t x v ≤ C * d * B v
  /-- `ρ_f ≤ C ε K(t)` off the focusing time (from `f ≤ 2εW` and (2.4)). -/
  density : ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 2) ∧ ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x,
    ρ (slabSol d) t x ≤ M t ∧ ∫⁻ w, ENNReal.ofReal (slabSol d t x w) ≤ ENNReal.ofReal (M t)
  /-- The Fourier estimate (4.3) at time two, uniformly in the amplitude (§4). -/
  fourier : FourierUniform

/-! ### The Cauchy problem from time two -/

/-- The properties of the phase slice `f₂ = f(2)` which the continuation
argument of §5 uses. `M₀` is the constant of the Fourier bound (4.3) for
`g = f/ε`. -/
structure StartData (d M₀ : ℝ) (f₂ : Vel → Vel → ℝ) : Prop where
  /-- Joint continuity. -/
  continuous : Continuous (fun z : Vel × Vel => f₂ z.1 z.2)
  /-- Periodicity in position. -/
  periodic : ∀ x v (k : Lattice), f₂ (x + lat k) v = f₂ x v
  /-- Strict positivity. -/
  pos : ∀ x v, 0 < f₂ x v
  /-- The weighted bound `f(2) ≤ 2εW(2)`. -/
  le_W : ∀ x v, f₂ x v ≤ 2 * d * W 2 x v
  /-- The conserved quantities are those of the datum. -/
  conserved : Conserved d (fun _ => f₂) 0
  /-- Absolute convergence of the entropy. -/
  entropy : Integrable (fun z : Vel × Vel => f₂ z.1 z.2 * Real.log (f₂ z.1 z.2)) phase
  /-- The entropy is at most that of the datum. -/
  entropy_le : (∫ z, f₂ z.1 z.2 * Real.log (f₂ z.1 z.2) ∂phase) ≤
    ∫ z, datum d z.1 z.2 * Real.log (datum d z.1 z.2) ∂phase
  /-- `|log f(2)| ≲ V²`. -/
  log_bound : ∃ C : ℝ, ∀ x v, |Real.log (f₂ x v)| ≤ C * bracket v ^ 2
  /-- The Fourier bound (4.3) at time two with constant `M₀` for `g = f/ε`. -/
  fourier : FourierBound (M₀ * d) f₂ 2
  /-- A bound on the density. -/
  density : ∃ Mρ : ℝ, ∀ x, (∫ w, f₂ x w) ≤ Mρ ∧ ∫⁻ w, ENNReal.ofReal (f₂ x w) ≤ ENNReal.ofReal Mρ
  /-- `f(2) ≲ ε B(V)`. -/
  profile : ∃ C' : ℝ, ∀ x v, f₂ x v ≤ C' * d * B v

/-- The integrated equation on the free line with initial point `z`, between
the times `t₀` and `T`, with the gain and the loss separately integrable. -/
structure MildLineFrom (t₀ T : ℝ) (f : Gas) (z : Vel × Vel) : Prop where
  /-- At almost every time the two velocity integrals exist. -/
  velocity : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
    Integrable (gainTerm κ (f s (z.1 + s • z.2)) (f s (z.1 + s • z.2)) z.2)
      collisionMeasure ∧
    Integrable (fun w : Vel => f s (z.1 + s • z.2) w)
  /-- Time integrability of the gain. -/
  gain_time : IntegrableOn (fun s => gain κ f f s (z.1 + s • z.2) z.2) (Icc t₀ T)
  /-- Time integrability of the loss. -/
  loss_time : IntegrableOn (fun s => f s (z.1 + s • z.2) z.2 *
    loss κ f s (z.1 + s • z.2) z.2) (Icc t₀ T)
  /-- The integrated equation from `t₀` up to each time of `[t₀,T]`. -/
  equation : ∀ t ∈ Icc t₀ T, f t (z.1 + t • z.2) z.2 =
    f t₀ (z.1 + t₀ • z.2) z.2 + ∫ s in Icc t₀ t, collisionRhs κ f s (z.1 + s • z.2) z.2

/-- The properties of the continuation `G` on `[2,∞)` of a slice `f₂` at time
two, with the global constant `C` of the sup bound and the constants `P n` of
the profile bound on `[2, n]`. -/
structure ContinuationFrom (d C : ℝ) (P : ℕ → ℝ) (f₂ : Vel → Vel → ℝ) (G : Gas) : Prop where
  /-- Joint measurability. -/
  borel : BorelGas G
  /-- Periodicity in position. -/
  periodic : Periodic G
  /-- Initial values at time two. -/
  init : ∀ x v, G 2 x v = f₂ x v
  /-- Positivity and the uniform bound `G ≤ Cε`. -/
  bounds : ∀ t ∈ Ici (2 : ℝ), ∀ x v, 0 < G t x v ∧ G t x v ≤ C * d
  /-- The mild equation on every free line. -/
  lines : ∀ T : ℝ, 2 ≤ T → ∀ z, MildLineFrom 2 T G z
  /-- Conservation. -/
  conserved : ∀ t ∈ Ici (2 : ℝ), Conserved d G t
  /-- Joint continuity. -/
  continuous : ContinuousOn (fun p : ℝ × Vel × Vel => G p.1 p.2.1 p.2.2) (Ici 2 ×ˢ univ)
  /-- Absolute convergence of the entropy. -/
  entropy : ∀ t ∈ Ici (2 : ℝ),
    Integrable (fun z : Vel × Vel => G t z.1 z.2 * Real.log (G t z.1 z.2)) phase
  /-- Continuity in `L¹(V² dx dv)`. -/
  weighted : ∀ t₀ ∈ Ici (2 : ℝ), Tendsto (fun t => ∫ z, bracket z.2 ^ 2 *
    |G t z.1 z.2 - G t₀ z.1 z.2| ∂phase) (𝓝[Ici 2] t₀) (𝓝 0)
  /-- `G ≤ C_T ε B(V)` on finite intervals, with `C_T = P ⌈T⌉₊`. -/
  profile : ∀ T : ℝ, ∀ t ∈ Icc 2 T, ∀ x v, G t x v ≤ P ⌈T⌉₊ * d * B v
  /-- Integrable density bound on finite intervals. -/
  density : ∀ T : ℝ, ∃ M : ℝ → ℝ, IntegrableOn M (Icc 2 T) ∧ ∀ t ∈ Icc 2 T, ∀ x,
    ρ G t x ≤ M t ∧ ∫⁻ w, ENNReal.ofReal (G t x w) ≤ ENNReal.ofReal (M t)

/-- The entropy `∬ f log f` of the datum (1.2). -/
def datumEntropy (d : ℝ) : ℝ := ∫ z, datum d z.1 z.2 * Real.log (datum d z.1 z.2) ∂phase

/-- A conservative mild solution on `[a,b]` with values `f₀` at time `a` and
entropy at most `E`, with finite combined norm (weighted supremum and Fourier
bound), the regularity of the local construction of §5.1 and bounds on the
density and by the profile `B`. -/
structure SolBetween (d a b E : ℝ) (f₀ : Vel → Vel → ℝ) (L : Gas) : Prop where
  /-- Joint measurability. -/
  borel : BorelGas L
  /-- Periodicity in position. -/
  periodic : Periodic L
  /-- Values at the initial time. -/
  init : ∀ x v, L a x v = f₀ x v
  /-- Strict positivity. -/
  pos : ∀ t ∈ Icc a b, ∀ x v, 0 < L t x v
  /-- The mild equation on every free line. -/
  lines : ∀ z, MildLineFrom a b L z
  /-- Conservation. -/
  conserved : ∀ t ∈ Icc a b, Conserved d L t
  /-- Joint continuity. -/
  continuous : ContinuousOn (fun p : ℝ × Vel × Vel => L p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ)
  /-- Absolute convergence of the entropy. -/
  entropy : ∀ t ∈ Icc a b,
    Integrable (fun z : Vel × Vel => L t z.1 z.2 * Real.log (L t z.1 z.2)) phase
  /-- The entropy is at most `E`. -/
  entropy_le : ∀ t ∈ Icc a b, (∫ z, L t z.1 z.2 * Real.log (L t z.1 z.2) ∂phase) ≤ E
  /-- Continuity in `L¹(V² dx dv)`. -/
  weighted : ∀ s₀ ∈ Icc a b, Tendsto (fun t => ∫ z, bracket z.2 ^ 2 *
    |L t z.1 z.2 - L s₀ z.1 z.2| ∂phase) (𝓝[Icc a b] s₀) (𝓝 0)
  /-- Finite weighted supremum norm. -/
  normW : ∃ A : ℝ, ∀ t ∈ Icc a b, ∀ x v, L t x v ≤ A * d * W t x v
  /-- Finite Fourier norm. -/
  normF : ∃ M : ℝ, ∀ t ∈ Icc a b, FourierBound (M * d) (L t) t
  /-- `|log f| ≲ V²`. -/
  log_bound : ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x v, |Real.log (L t x v)| ≤ C * bracket v ^ 2
  /-- A bound on the density. -/
  density : ∃ Mρ : ℝ, ∀ t ∈ Icc a b, ∀ x,
    ρ L t x ≤ Mρ ∧ ∫⁻ w, ENNReal.ofReal (L t x w) ≤ ENNReal.ofReal Mρ
  /-- `f ≲ ε B(V)`. -/
  profile : ∃ C' : ℝ, ∀ t ∈ Icc a b, ∀ x v, L t x v ≤ C' * d * B v

/-- Data at a time `t₀ ≥ 2` for the local extension of §5.1, with the
combined norm bounded by `A` (weighted supremum `sup g/W`) and `M`
(Fourier bound), where `g = f/ε`. -/
structure LocalData (d A M t₀ : ℝ) (f₀ : Vel → Vel → ℝ) : Prop where
  /-- Joint continuity. -/
  continuous : Continuous (fun z : Vel × Vel => f₀ z.1 z.2)
  /-- Periodicity in position. -/
  periodic : ∀ x v (k : Lattice), f₀ (x + lat k) v = f₀ x v
  /-- Strict positivity. -/
  pos : ∀ x v, 0 < f₀ x v
  /-- The weighted supremum bound. -/
  le_W : ∀ x v, f₀ x v ≤ A * d * W t₀ x v
  /-- The Fourier bound. -/
  fourier : FourierBound (M * d) f₀ t₀
  /-- The conserved quantities are those of the datum. -/
  conserved : Conserved d (fun _ => f₀) 0
  /-- Absolute convergence of the entropy. -/
  entropy : Integrable (fun z : Vel × Vel => f₀ z.1 z.2 * Real.log (f₀ z.1 z.2)) phase
  /-- `|log f₀| ≲ V²`. -/
  log_bound : ∃ C : ℝ, ∀ x v, |Real.log (f₀ x v)| ≤ C * bracket v ^ 2

/-- The statement of the local extension (§5.1), proved in `Torus/Global/Local.lean`. For `t ≥ 2` the estimates (2.4) and (2.6) hold
with `K = 1`; the signed integral map (2.9) started from `f₀` at `t₀`
contracts in the combined norm (`sup|g|/W`, `sup⟨ζ⟩⁶|φ_k|/b_k`) on intervals of
length `h` with `4Cε√h·max(A,M) < 1`, by (2.6) and (4.5); its fixed point
agrees with the positive iteration (local uniqueness, smaller `h`), which gives
positivity, continuity, the mild equation on every line, conservation and the
entropy inequality (energy iteration), weighted continuity, `|log f| ≲ V²` from
the transported lower bound, and the density and profile bounds from `f ≤ 2AεW`. -/
def LocalCauchyStatement : Prop := ∀ d A M : ℝ, 0 < d → ∃ h : ℝ, 0 < h ∧ ∀ t₀ : ℝ, 2 ≤ t₀ →
    ∀ f₀ : Vel → Vel → ℝ, LocalData d A M t₀ f₀ → ∃ L : Gas,
      SolBetween d t₀ (t₀ + h) (∫ z, f₀ z.1 z.2 * Real.log (f₀ z.1 z.2) ∂phase) f₀ L

/-- The statement of the a priori bounds (§5.1–§5.3), proved in `Torus/Global/APriori.lean`. For solutions continuing a time-two
slice with the properties `StartData`: the uniform Fourier bound with constant
`M` (zero mode by damping `e^{-εm(t-s)}`, the characteristic-function estimate
`|φ₀(η)| ≤ θm` for `|η| ≥ 1` from entropy and energy, absorption at exponents
`a` then `6`; non-zero modes by (4.5); bootstrap by continuity of the running
supremum, `ε` small), the Gronwall bound for `A_W = sup g/W` on finite
intervals (via `A_B`), and the uniform bound `‖g‖_∞ ≲ 1` from
`∫‖ρ − m‖_∞ ≲ 1` and Fourier inversion of the gain. -/
def APrioriStatement : Prop := ∀ M₀ : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∃ C M : ℝ, ∃ Γ : ℝ → ℝ,
    ∀ d : ℝ, 0 < d → d ≤ ε →
    ∀ f₂ : Vel → Vel → ℝ, StartData d M₀ f₂ → ∀ T₁ : ℝ, ∀ T ≤ T₁, ∀ G : Gas,
      SolBetween d 2 T (datumEntropy d) f₂ G → ∀ t ∈ Icc 2 T,
        (∀ x v, G t x v ≤ C * d ∧ G t x v ≤ Γ T₁ * d * W t x v) ∧
        FourierBound (M * d) (G t) t

/-! ### Gluing across time two -/

/-- The right side of (1.1) at time `s` only depends on the slice at time `s`. -/
theorem collisionRhs_congr {f g : Gas} {s : ℝ} (h : f s = g s) (x v : Vel) :
    collisionRhs κ f s x v = collisionRhs κ g s x v := by
  simp only [collisionRhs, gain, loss, h]

/-- A mild line only depends on the solution on the time slab. -/
theorem MildLine.congr {d T : ℝ} {f g : Gas} {z : Vel × Vel} (h : MildLine d T f z)
    (hfg : ∀ s ∈ Icc 0 T, f s = g s) : MildLine d T g z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h.velocity, ae_restrict_mem measurableSet_Icc] with s hs hsm
    rw [← hfg s hsm]; exact hs
  · exact h.gain_time.congr_fun (fun s hs => by simp only [gain, hfg s hs]) measurableSet_Icc
  · exact h.loss_time.congr_fun (fun s hs => by simp only [loss, hfg s hs]) measurableSet_Icc
  · intro t ht
    rw [← hfg t ht, h.equation t ht]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc
      (fun s hs => collisionRhs_congr (hfg s ⟨hs.1, hs.2.trans ht.2⟩) _ _)

/-- A mild line from `t₀` only depends on the solution on `[t₀,T]`. -/
theorem MildLineFrom.congr {t₀ T : ℝ} {f g : Gas} {z : Vel × Vel} (h : MildLineFrom t₀ T f z)
    (hfg : ∀ s ∈ Icc t₀ T, f s = g s) : MildLineFrom t₀ T g z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h.velocity, ae_restrict_mem measurableSet_Icc] with s hs hsm
    rw [← hfg s hsm]; exact hs
  · exact h.gain_time.congr_fun (fun s hs => by simp only [gain, hfg s hs]) measurableSet_Icc
  · exact h.loss_time.congr_fun (fun s hs => by simp only [loss, hfg s hs]) measurableSet_Icc
  · intro t ht
    rw [← hfg t ht, ← hfg t₀ ⟨le_rfl, ht.1.trans ht.2⟩, h.equation t ht]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc
      (fun s hs => collisionRhs_congr (hfg s ⟨hs.1, hs.2.trans ht.2⟩) _ _)

/-- Restriction of a mild line to a shorter slab. -/
theorem MildLine.mono {d T T' : ℝ} {f : Gas} {z : Vel × Vel} (h : MildLine d T f z)
    (hT : T' ≤ T) : MildLine d T' f z := by
  have hsub : Icc (0 : ℝ) T' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT
  exact ⟨ae_restrict_of_ae_restrict_of_subset hsub h.velocity, h.gain_time.mono_set hsub,
    h.loss_time.mono_set hsub, fun t ht => h.equation t (hsub ht)⟩

/-- Gluing a mild line on `[0,2]` and a mild line from time two. -/
theorem MildLine.glue {d T : ℝ} {f : Gas} {z : Vel × Vel} (hT : 2 ≤ T)
    (h₁ : MildLine d 2 f z) (h₂ : MildLineFrom 2 T f z) : MildLine d T f z := by
  have hU : Icc (0 : ℝ) 2 ∪ Icc 2 T = Icc 0 T := Icc_union_Icc_eq_Icc (by norm_num) hT
  have hgain : IntegrableOn (fun s => gain κ f f s (z.1 + s • z.2) z.2) (Icc 0 T) := by
    rw [← hU]; exact h₁.gain_time.union h₂.gain_time
  have hloss : IntegrableOn (fun s => f s (z.1 + s • z.2) z.2 *
      loss κ f s (z.1 + s • z.2) z.2) (Icc 0 T) := by
    rw [← hU]; exact h₁.loss_time.union h₂.loss_time
  have hrhs : IntegrableOn (fun s => collisionRhs κ f s (z.1 + s • z.2) z.2) (Icc 0 T) :=
    hgain.sub hloss
  refine ⟨?_, hgain, hloss, ?_⟩
  · rw [← hU, ae_restrict_union_iff]; exact ⟨h₁.velocity, h₂.velocity⟩
  · intro t ht
    rcases le_total t 2 with h | h
    · exact h₁.equation t ⟨ht.1, h⟩
    · rw [h₂.equation t ⟨h, ht.2⟩, h₁.equation 2 ⟨by norm_num, le_rfl⟩, add_assoc]
      congr 1
      simp only [integral_Icc_eq_integral_Ioc]
      rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 2) h]
      exact (setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hrhs.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hT)))
        (hrhs.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) ht.2)))).symm

/-- Conservation at time `t` only depends on the slice at time `t`. -/
private theorem conserved_congr {d t : ℝ} {f g : Gas} (h : f t = g t) :
    Conserved d f t ↔ Conserved d g t := by
  unfold Conserved ConservesMoment; rw [h]

/-- The density at time `t` only depends on the slice at time `t`. -/
private theorem rho_congr {f g : Gas} {t : ℝ} (h : f t = g t) (x : Vel) : ρ f t x = ρ g t x := by
  unfold ρ density; rw [h]

/-- Gluing at time `b`: `f` up to time `b`, then `G`. -/
def glued (b : ℝ) (f G : Gas) : Gas := fun t => if t ≤ b then f t else G t

/-- The glued function before the cut. -/
private theorem glued_of_le {b : ℝ} {f G : Gas} {t : ℝ} (ht : t ≤ b) : glued b f G t = f t := by
  simp only [glued, ht, ↓reduceIte]

/-- The glued function after the cut, when the two pieces agree at the cut. -/
private theorem glued_of_ge {b : ℝ} {f G : Gas} (h2 : f b = G b) {t : ℝ} (ht : b ≤ t) :
    glued b f G t = G t := by
  rcases ht.lt_or_eq with h | h
  · simp only [glued, not_le.mpr h, ↓reduceIte]
  · subst h; rw [glued_of_le le_rfl, h2]

/-- Gluing preserves joint measurability. -/
private theorem glued_borel (b : ℝ) {f G : Gas} (hf : BorelGas f) (hG : BorelGas G) :
    BorelGas (glued b f G) := by
  unfold BorelGas
  have : (fun z : ℝ × Vel × Vel => glued b f G z.1 z.2.1 z.2.2) =
      fun z => if z.1 ≤ b then f z.1 z.2.1 z.2.2 else G z.1 z.2.1 z.2.2 := by
    funext z; simp only [glued]; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hf hG

/-- The Fourier bound is monotone in the constant. -/
theorem FourierBound.mono {M M' t : ℝ} {g : Vel → Vel → ℝ} (h : FourierBound M g t)
    (hM : M ≤ M') : FourierBound M' g t :=
  fun k η => (h k η).trans (mul_le_mul_of_nonneg_right hM (B_pos (lat k)).le)

/-- Restriction of a mild line from `t₀` to a shorter interval. -/
theorem MildLineFrom.mono {t₀ T T' : ℝ} {f : Gas} {z : Vel × Vel} (h : MildLineFrom t₀ T f z)
    (hT : T' ≤ T) : MildLineFrom t₀ T' f z := by
  have hsub : Icc t₀ T' ⊆ Icc t₀ T := Icc_subset_Icc le_rfl hT
  exact ⟨ae_restrict_of_ae_restrict_of_subset hsub h.velocity, h.gain_time.mono_set hsub,
    h.loss_time.mono_set hsub, fun t ht => h.equation t (hsub ht)⟩

/-- Gluing two mild lines at an intermediate time. -/
theorem MildLineFrom.glue {a b c : ℝ} {f : Gas} {z : Vel × Vel} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : MildLineFrom a b f z) (h₂ : MildLineFrom b c f z) : MildLineFrom a c f z := by
  have hU : Icc a b ∪ Icc b c = Icc a c := Icc_union_Icc_eq_Icc hab hbc
  have hgain : IntegrableOn (fun s => gain κ f f s (z.1 + s • z.2) z.2) (Icc a c) := by
    rw [← hU]; exact h₁.gain_time.union h₂.gain_time
  have hloss : IntegrableOn (fun s => f s (z.1 + s • z.2) z.2 *
      loss κ f s (z.1 + s • z.2) z.2) (Icc a c) := by
    rw [← hU]; exact h₁.loss_time.union h₂.loss_time
  have hrhs : IntegrableOn (fun s => collisionRhs κ f s (z.1 + s • z.2) z.2) (Icc a c) :=
    hgain.sub hloss
  refine ⟨?_, hgain, hloss, ?_⟩
  · rw [← hU, ae_restrict_union_iff]; exact ⟨h₁.velocity, h₂.velocity⟩
  · intro t ht
    rcases le_total t b with h | h
    · exact h₁.equation t ⟨ht.1, h⟩
    · rw [h₂.equation t ⟨h, ht.2⟩, h₁.equation b ⟨hab, le_rfl⟩, add_assoc]
      congr 1
      simp only [integral_Icc_eq_integral_Ioc]
      rw [← Ioc_union_Ioc_eq_Ioc hab h]
      exact (setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hrhs.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hbc)))
        (hrhs.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hab ht.2)))).symm

/-- A limit within `[a,c]` from the limits within `[a,b]` and `[b,c]`. -/
private theorem tendsto_split_Icc {φ : ℝ → ℝ} {a b c t₀ : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : t₀ ∈ Icc a b → Tendsto φ (𝓝[Icc a b] t₀) (𝓝 0))
    (h₂ : t₀ ∈ Icc b c → Tendsto φ (𝓝[Icc b c] t₀) (𝓝 0)) :
    Tendsto φ (𝓝[Icc a c] t₀) (𝓝 0) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc, nhdsWithin_union]
  refine Tendsto.sup ?_ ?_
  · by_cases h : t₀ ∈ Icc a b
    · exact h₁ h
    · rw [(notMem_closure_iff_nhdsWithin_eq_bot).mp (by rwa [closure_Icc])]; exact tendsto_bot
  · by_cases h : t₀ ∈ Icc b c
    · exact h₂ h
    · rw [(notMem_closure_iff_nhdsWithin_eq_bot).mp (by rwa [closure_Icc])]; exact tendsto_bot

private theorem le_max_left_mul {u A₁ A₂ d w : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w)
    (h : u ≤ A₁ * d * w) : u ≤ max A₁ A₂ * d * w :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hd) hw)

private theorem le_max_right_mul {u A₁ A₂ d w : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w)
    (h : u ≤ A₂ * d * w) : u ≤ max A₁ A₂ * d * w :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hd) hw)

/-- Restriction of a solution to a shorter interval. -/
theorem SolBetween.mono {d a b b' E : ℝ} {f₀ : Vel → Vel → ℝ} {L : Gas}
    (h : SolBetween d a b E f₀ L) (hb : b' ≤ b) : SolBetween d a b' E f₀ L := by
  have hs : Icc a b' ⊆ Icc a b := Icc_subset_Icc le_rfl hb
  obtain ⟨A, hA⟩ := h.normW
  obtain ⟨M, hM⟩ := h.normF
  obtain ⟨C, hC⟩ := h.log_bound
  obtain ⟨Mρ, hMρ⟩ := h.density
  obtain ⟨C', hC'⟩ := h.profile
  exact ⟨h.borel, h.periodic, h.init, fun t ht => h.pos t (hs ht), fun z => (h.lines z).mono hb,
    fun t ht => h.conserved t (hs ht), h.continuous.mono (prod_mono hs subset_rfl),
    fun t ht => h.entropy t (hs ht), fun t ht => h.entropy_le t (hs ht),
    fun s₀ hs₀ => (h.weighted s₀ (hs hs₀)).mono_left (nhdsWithin_mono _ hs),
    ⟨A, fun t ht => hA t (hs ht)⟩, ⟨M, fun t ht => hM t (hs ht)⟩, ⟨C, fun t ht => hC t (hs ht)⟩,
    ⟨Mρ, fun t ht => hMρ t (hs ht)⟩, ⟨C', fun t ht => hC' t (hs ht)⟩⟩

/-- Extension of a solution on `[a,b]` by a local solution on `[b,c]` started
from its slice at time `b`. -/
theorem SolBetween.extend {d a b c E : ℝ} {f₀ : Vel → Vel → ℝ} {G L : Gas} (hd : 0 < d)
    (hab : a ≤ b) (hbc : b ≤ c) (hG : SolBetween d a b E f₀ G)
    (hL : SolBetween d b c (∫ z, G b z.1 z.2 * Real.log (G b z.1 z.2) ∂phase) (G b) L) :
    SolBetween d a c E f₀ (glued b G L) ∧ ∀ t ≤ b, glued b G L t = G t := by
  have hGL : G b = L b := by funext x v; rw [hL.init]
  have hF1 : ∀ t, t ≤ b → glued b G L t = G t := fun t ht => glued_of_le ht
  have hF2 : ∀ t, b ≤ t → glued b G L t = L t := fun t ht => glued_of_ge hGL ht
  refine ⟨?_, hF1⟩
  have hdW : ∀ t x v, 0 ≤ W t x v := fun t x v => (W_pos t x v).le
  have hB : ∀ v, 0 ≤ B v := fun v => (B_pos v).le
  obtain ⟨A₁, hA₁⟩ := hG.normW
  obtain ⟨A₂, hA₂⟩ := hL.normW
  obtain ⟨M₁, hM₁⟩ := hG.normF
  obtain ⟨M₂, hM₂⟩ := hL.normF
  obtain ⟨C₁, hC₁⟩ := hG.log_bound
  obtain ⟨C₂, hC₂⟩ := hL.log_bound
  obtain ⟨R₁, hR₁⟩ := hG.density
  obtain ⟨R₂, hR₂⟩ := hL.density
  obtain ⟨P₁, hP₁⟩ := hG.profile
  obtain ⟨P₂, hP₂⟩ := hL.profile
  refine ⟨glued_borel b hG.borel hL.borel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x v k
    rcases le_total t b with h | h
    · rw [hF1 t h]; exact hG.periodic t x v k
    · rw [hF2 t h]; exact hL.periodic t x v k
  · intro x v; rw [hF1 a hab]; exact hG.init x v
  · intro t ht x v
    rcases le_total t b with h | h
    · rw [hF1 t h]; exact hG.pos t ⟨ht.1, h⟩ x v
    · rw [hF2 t h]; exact hL.pos t ⟨h, ht.2⟩ x v
  · intro z
    exact MildLineFrom.glue hab hbc ((hG.lines z).congr (fun s hs => (hF1 s hs.2).symm))
      ((hL.lines z).congr (fun s hs => (hF2 s hs.1).symm))
  · intro t ht
    rcases le_total t b with h | h
    · exact (conserved_congr (hF1 t h)).mpr (hG.conserved t ⟨ht.1, h⟩)
    · exact (conserved_congr (hF2 t h)).mpr (hL.conserved t ⟨h, ht.2⟩)
  · rw [← Icc_union_Icc_eq_Icc hab hbc, union_prod]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_univ)
      (isClosed_Icc.prod isClosed_univ)
    · exact hG.continuous.congr (fun p hp => by simp only [hF1 p.1 hp.1.2])
    · exact hL.continuous.congr (fun p hp => by simp only [hF2 p.1 hp.1.1])
  · intro t ht
    rcases le_total t b with h | h
    · rw [hF1 t h]; exact hG.entropy t ⟨ht.1, h⟩
    · rw [hF2 t h]; exact hL.entropy t ⟨h, ht.2⟩
  · intro t ht
    rcases le_total t b with h | h
    · rw [hF1 t h]; exact hG.entropy_le t ⟨ht.1, h⟩
    · rw [hF2 t h]; exact (hL.entropy_le t ⟨h, ht.2⟩).trans (hG.entropy_le b ⟨hab, le_rfl⟩)
  · intro s₀ _
    refine tendsto_split_Icc hab hbc (fun h => ?_) (fun h => ?_)
    · refine (hG.weighted s₀ h).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hF1 t ht.2, hF1 s₀ h.2]
    · refine (hL.weighted s₀ h).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hF2 t ht.1, hF2 s₀ h.1]
  · refine ⟨max A₁ A₂, fun t ht x v => ?_⟩
    rcases le_total t b with h | h
    · rw [hF1 t h]; exact le_max_left_mul hd.le (hdW t x v) (hA₁ t ⟨ht.1, h⟩ x v)
    · rw [hF2 t h]; exact le_max_right_mul hd.le (hdW t x v) (hA₂ t ⟨h, ht.2⟩ x v)
  · refine ⟨max M₁ M₂, fun t ht => ?_⟩
    rcases le_total t b with h | h
    · rw [hF1 t h]
      exact (hM₁ t ⟨ht.1, h⟩).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
    · rw [hF2 t h]
      exact (hM₂ t ⟨h, ht.2⟩).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)
  · refine ⟨max C₁ C₂, fun t ht x v => ?_⟩
    rcases le_total t b with h | h
    · rw [hF1 t h]
      exact (hC₁ t ⟨ht.1, h⟩ x v).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · rw [hF2 t h]
      exact (hC₂ t ⟨h, ht.2⟩ x v).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · refine ⟨max R₁ R₂, fun t ht x => ?_⟩
    rcases le_total t b with h | h
    · rw [rho_congr (hF1 t h), hF1 t h]
      obtain ⟨h1, h2⟩ := hR₁ t ⟨ht.1, h⟩ x
      exact ⟨h1.trans (le_max_left _ _), h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
    · rw [rho_congr (hF2 t h), hF2 t h]
      obtain ⟨h1, h2⟩ := hR₂ t ⟨h, ht.2⟩ x
      exact ⟨h1.trans (le_max_right _ _), h2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  · refine ⟨max P₁ P₂, fun t ht x v => ?_⟩
    rcases le_total t b with h | h
    · rw [hF1 t h]; exact le_max_left_mul hd.le (hB v) (hP₁ t ⟨ht.1, h⟩ x v)
    · rw [hF2 t h]; exact le_max_right_mul hd.le (hB v) (hP₂ t ⟨h, ht.2⟩ x v)

/-- The data for the local extension at the end of a solution interval. -/
private theorem SolBetween.localData {d a b E A M : ℝ} {f₀ : Vel → Vel → ℝ} {G : Gas}
    (hG : SolBetween d a b E f₀ G) (hab : a ≤ b) (hW : ∀ x v, G b x v ≤ A * d * W b x v)
    (hF : FourierBound (M * d) (G b) b) : LocalData d A M b (G b) := by
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨C, hC⟩ := hG.log_bound
  exact ⟨hG.continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨hb, mem_univ _⟩), fun x v k => hG.periodic b x v k, hG.pos b hb, hW, hF,
    hG.conserved b hb, hG.entropy b hb, ⟨C, hC b hb⟩⟩

/-- The constant continuation on the degenerate interval `[2,2]`. -/
private theorem solBetween_base {d M₀ : ℝ} {f₂ : Vel → Vel → ℝ} (hs : StartData d M₀ f₂) :
    SolBetween d 2 2 (datumEntropy d) f₂ (fun _ => f₂) := by
  have hnull : (volume.restrict (Icc (2 : ℝ) 2)) = 0 := by
    rw [Icc_self, Measure.restrict_eq_zero]; exact Real.volume_singleton
  have h22 : ∀ t ∈ Icc (2 : ℝ) 2, t = 2 := fun t ht => le_antisymm ht.2 ht.1
  obtain ⟨C, hC⟩ := hs.log_bound
  obtain ⟨Mρ, hMρ⟩ := hs.density
  obtain ⟨C', hC'⟩ := hs.profile
  refine ⟨hs.continuous.measurable.comp measurable_snd, fun t x v k => hs.periodic x v k,
    fun x v => rfl, fun t _ x v => hs.pos x v, fun z => ?_, fun t _ => hs.conserved,
    (hs.continuous.comp continuous_snd).continuousOn, fun t _ => hs.entropy,
    fun t _ => hs.entropy_le, fun s₀ _ => ?_, ⟨2, fun t ht x v => ?_⟩, ⟨M₀, fun t ht => ?_⟩,
    ⟨C, fun t _ => hC⟩, ⟨Mρ, fun t _ => hMρ⟩, ⟨C', fun t _ => hC'⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hnull]; simp
    · unfold IntegrableOn; rw [hnull]; exact integrable_zero_measure
    · unfold IntegrableOn; rw [hnull]; exact integrable_zero_measure
    · intro t ht; rw [h22 t ht, hnull, integral_zero_measure, add_zero]
  · simp only [sub_self, abs_zero, mul_zero, integral_zero]; exact tendsto_const_nhds
  · rw [h22 t ht]; exact hs.le_W x v
  · rw [h22 t ht]; exact hs.fourier

/-- Dependent choice along `ℕ` with a relation between consecutive terms. -/
theorem exists_chain {α : Type*} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop)
    (h0 : ∃ a, P 0 a) (step : ∀ n a, P n a → ∃ b, P (n + 1) b ∧ R n a b) :
    ∃ s : ℕ → α, ∀ n, P n (s n) ∧ R n (s n) (s (n + 1)) := by
  obtain ⟨a₀, ha₀⟩ := h0
  choose g hg using step
  let s' : ∀ n, {a // P n a} := fun n =>
    Nat.rec (motive := fun n => {a // P n a}) ⟨a₀, ha₀⟩
      (fun n x => ⟨g n x.1 x.2, (hg n x.1 x.2).1⟩) n
  exact ⟨fun n => (s' n).1, fun n => ⟨(s' n).2, (hg n _ (s' n).2).2⟩⟩

/-- A consistent chain of solutions on `[2, 2+n]` defines the continuation. -/
theorem continuation_of_chain {d C : ℝ} {P : ℕ → ℝ} {f₂ : Vel → Vel → ℝ} (s : ℕ → Gas)
    (hs : ∀ n : ℕ, SolBetween d 2 (2 + (n : ℝ)) (datumEntropy d) f₂ (s n))
    (hR : ∀ n : ℕ, ∀ t ≤ 2 + (n : ℝ), s (n + 1) t = s n t)
    (hC : ∀ n : ℕ, ∀ t ∈ Icc 2 (2 + (n : ℝ)), ∀ x v, s n t x v ≤ C * d)
    (hP : ∀ n : ℕ, ∀ t ∈ Icc 2 (2 + (n : ℝ)), ∀ x v, s n t x v ≤ P n * d * B v) :
    ContinuationFrom d C P f₂ (fun t => s ⌈t⌉₊ t) := by
  have hmono : ∀ n m : ℕ, n ≤ m → ∀ t ≤ 2 + (n : ℝ), s m t = s n t := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro t _; rfl
    | succ m hnm ih =>
      intro t ht
      have : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
      rw [hR m t (by linarith), ih t ht]
  set G : Gas := fun t => s ⌈t⌉₊ t with hG
  have hagree : ∀ n : ℕ, ∀ t : ℝ, t ≤ n → G t = s n t := by
    intro n t htn
    have h1 := Nat.le_ceil t
    exact (hmono ⌈t⌉₊ n (Nat.ceil_le.mpr htn) t (by linarith)).symm
  have hmem : ∀ n : ℕ, ∀ t : ℝ, 2 ≤ t → t ≤ n → t ∈ Icc 2 (2 + (n : ℝ)) :=
    fun n t h2 hn => ⟨h2, by linarith⟩
  have hnbhd : ∀ (n : ℕ) (t₀ : ℝ), t₀ < n → Icc 2 (n : ℝ) ∈ 𝓝[Ici 2] t₀ := by
    intro n t₀ h
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold BorelGas
    have hm : Measurable (fun q : (ℝ × Vel × Vel) × ℕ => s q.2 q.1.1 q.1.2.1 q.1.2.2) :=
      measurable_from_prod_countable_left (fun n => (hs n).borel)
    exact hm.comp (measurable_id.prodMk (Nat.measurable_ceil.comp measurable_fst))
  · intro t x v k; exact (hs ⌈t⌉₊).periodic t x v k
  · intro x v; exact (hs ⌈(2 : ℝ)⌉₊).init x v
  · intro t ht x v
    have hm := hmem ⌈t⌉₊ t ht (Nat.le_ceil t)
    exact ⟨(hs ⌈t⌉₊).pos t hm x v, hC ⌈t⌉₊ t hm x v⟩
  · intro T hT z
    have h1 := Nat.le_ceil T
    exact (((hs ⌈T⌉₊).lines z).mono (by linarith)).congr
      (fun t ht => (hagree ⌈T⌉₊ t (ht.2.trans h1)).symm)
  · intro t ht
    exact (conserved_congr (hagree ⌈t⌉₊ t (Nat.le_ceil t))).mpr
      ((hs ⌈t⌉₊).conserved t (hmem _ t ht (Nat.le_ceil t)))
  · intro p hp
    set n : ℕ := ⌈p.1⌉₊ + 1
    have hpn : p.1 < n := by
      have := Nat.le_ceil p.1
      simp only [n, Nat.cast_add, Nat.cast_one]; linarith
    have hU : Icc 2 (n : ℝ) ×ˢ (univ : Set (Vel × Vel)) ∈ 𝓝[Ici 2 ×ˢ univ] p := by
      rw [mem_nhdsWithin]
      refine ⟨Iio (n : ℝ) ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hpn, mem_univ _⟩, ?_⟩
      rintro q ⟨⟨hq1, -⟩, hq2, -⟩
      exact ⟨⟨hq2, le_of_lt hq1⟩, mem_univ _⟩
    have hU' : Icc 2 (2 + (n : ℝ)) ×ˢ (univ : Set (Vel × Vel)) ∈ 𝓝[Ici 2 ×ˢ univ] p :=
      mem_of_superset hU (prod_mono (Icc_subset_Icc le_rfl (by linarith)) subset_rfl)
    have hc := ((hs n).continuous p ⟨hmem n p.1 hp.1 hpn.le, mem_univ _⟩).mono_of_mem_nhdsWithin
      hU'
    refine hc.congr_of_eventuallyEq ?_ (by simp only [hagree n p.1 hpn.le])
    filter_upwards [hU] with q hq
    simp only [hagree n q.1 hq.1.2]
  · intro t ht
    exact (hs ⌈t⌉₊).entropy t (hmem _ t ht (Nat.le_ceil t))
  · intro t₀ ht₀
    set n : ℕ := ⌈t₀⌉₊ + 1
    have htn : t₀ < n := by
      have := Nat.le_ceil t₀
      simp only [n, Nat.cast_add, Nat.cast_one]; linarith
    have h1 : Icc 2 (2 + (n : ℝ)) ∈ 𝓝[Ici 2] t₀ :=
      mem_of_superset (hnbhd n t₀ htn) (Icc_subset_Icc le_rfl (by linarith))
    refine (((hs n).weighted t₀ (hmem n t₀ ht₀ htn.le)).mono_left
      (nhdsWithin_le_of_mem h1)).congr' ?_
    filter_upwards [hnbhd n t₀ htn] with t ht
    rw [hagree n t ht.2, hagree n t₀ htn.le]
  · intro T t ht x v
    have h1 : t ≤ ⌈T⌉₊ := ht.2.trans (Nat.le_ceil T)
    rw [hagree _ t h1]
    exact hP _ t (hmem _ t ht.1 h1) x v
  · intro T
    obtain ⟨R, hR'⟩ := (hs ⌈T⌉₊).density
    refine ⟨fun _ => R, integrableOn_const measure_Icc_lt_top.ne, fun t ht x => ?_⟩
    have h1 : t ≤ ⌈T⌉₊ := ht.2.trans (Nat.le_ceil T)
    rw [rho_congr (hagree _ t h1), hagree _ t h1]
    exact hR' t (hmem _ t ht.1 h1) x

/-- The analytic core of §5: the global Cauchy problem from time two, from the
local extension `LocalCauchyStatement` and the a priori bounds `APrioriStatement` by a recursion
over time steps (no maximal-time argument). -/
theorem cauchy_from_two (hL : LocalCauchyStatement) (hA : APrioriStatement) (M₀ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∃ P : ℕ → ℝ, ∀ d : ℝ, 0 < d → d ≤ ε →
    ∀ f₂ : Vel → Vel → ℝ, StartData d M₀ f₂ → ∃ G : Gas, ContinuationFrom d C P f₂ G := by
  obtain ⟨ε, hε, C, M, Γ, hap⟩ := hA M₀
  obtain ⟨CWB, hCWB, hWB⟩ := W_le_B
  refine ⟨ε, hε, C, fun n => max (Γ (2 + n)) 0 * CWB, fun d hd hdε f₂ hs => ?_⟩
  have hap' := hap d hd hdε f₂ hs
  set E := datumEntropy d with hE
  have step : ∀ (n : ℕ) (G : Gas), SolBetween d 2 (2 + (n : ℝ)) E f₂ G →
      ∃ G' : Gas, SolBetween d 2 (2 + ((n + 1 : ℕ) : ℝ)) E f₂ G' ∧
        ∀ t ≤ 2 + (n : ℝ), G' t = G t := by
    intro n G hG
    set T₁ : ℝ := 2 + ((n + 1 : ℕ) : ℝ) with hT₁
    have hnT : 2 + (n : ℝ) ≤ T₁ := by rw [hT₁]; push_cast; linarith
    have hΓ := hap' T₁
    obtain ⟨h, hh, hloc⟩ := hL d (Γ T₁) M hd
    have inner : ∀ j : ℕ, ∃ G' : Gas, SolBetween d 2 (min (2 + n + j * h) T₁) E f₂ G' ∧
        ∀ t ≤ 2 + (n : ℝ), G' t = G t := by
      intro j
      induction j with
      | zero =>
        refine ⟨G, ?_, fun t _ => rfl⟩
        rw [Nat.cast_zero, zero_mul, add_zero, min_eq_left hnT]; exact hG
      | succ j ih =>
        obtain ⟨G₁, hG₁, hagr⟩ := ih
        have hjh : (0 : ℝ) ≤ j * h := mul_nonneg (Nat.cast_nonneg j) hh.le
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        by_cases hj : 2 + n + j * h ≤ T₁
        · rw [min_eq_left hj] at hG₁
          have hT'2 : (2 : ℝ) ≤ 2 + n + j * h := by linarith
          have hb := hΓ _ hj G₁ hG₁ _ ⟨hT'2, le_rfl⟩
          have hdata := hG₁.localData hT'2 (fun x v => (hb.1 x v).2) hb.2
          obtain ⟨L, hL⟩ := hloc _ hT'2 _ hdata
          obtain ⟨hext, hagr'⟩ := hG₁.extend hd hT'2 (le_add_of_nonneg_right hh.le) hL
          refine ⟨_, hext.mono ?_, fun t ht => (hagr' t (by linarith)).trans (hagr t ht)⟩
          refine (min_le_left _ _).trans (le_of_eq ?_)
          push_cast; ring
        · have hj' : ¬ (2 + n + ((j + 1 : ℕ) : ℝ) * h ≤ T₁) := by
            intro hc; apply hj; push_cast at hc; linarith
          rw [min_eq_right (le_of_not_ge hj)] at hG₁
          rw [min_eq_right (le_of_not_ge hj')]
          exact ⟨G₁, hG₁, hagr⟩
    obtain ⟨j, hj⟩ := exists_nat_ge (1 / h)
    obtain ⟨G', hG', hagr⟩ := inner j
    have hmin : min (2 + n + j * h) T₁ = T₁ := by
      apply min_eq_right
      have : 1 ≤ j * h := by rwa [div_le_iff₀ hh] at hj
      rw [hT₁]; push_cast; linarith
    rw [hmin] at hG'
    exact ⟨G', hG', hagr⟩
  have h0 : SolBetween d 2 (2 + ((0 : ℕ) : ℝ)) E f₂ (fun _ => f₂) := by
    rw [Nat.cast_zero, add_zero]; exact solBetween_base hs
  obtain ⟨s, hs'⟩ := exists_chain (fun n G => SolBetween d 2 (2 + (n : ℝ)) E f₂ G)
    (fun n G G' => ∀ t ≤ 2 + (n : ℝ), G' t = G t) ⟨_, h0⟩ step
  refine ⟨_, continuation_of_chain s (fun n => (hs' n).1) (fun n => (hs' n).2) ?_ ?_⟩
  · intro n t ht x v
    exact ((hap' (2 + n) (2 + n) le_rfl (s n) (hs' n).1 t ht).1 x v).1
  · intro n t ht x v
    have h1 := ((hap' (2 + n) (2 + n) le_rfl (s n) (hs' n).1 t ht).1 x v).2
    have hW0 := (W_pos t x v).le
    have hB0 := (B_pos v).le
    calc s n t x v ≤ Γ (2 + n) * d * W t x v := h1
      _ ≤ max (Γ (2 + n)) 0 * d * W t x v := by gcongr; exact le_max_left _ _
      _ ≤ max (Γ (2 + n)) 0 * d * (CWB * B v) := by gcongr; exact hWB t x v
      _ = max (Γ (2 + ↑n)) 0 * CWB * d * B v := by ring

private theorem one_le_bracket'' (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- Strict positivity of the slab solution on `[0,2]`. -/
theorem slabSol_pos {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (x v : Vel) : 0 < slabSol d t x v :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (datum_pos hd _ _))
    ((slabSol_spec hd hds).2.2.2.2 t ht x v).2.2.1

/-- The uniform sup bound of the slab solution on `[0,2]`. -/
private theorem slabSol_le {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) {CW : ℝ} (hCW : 0 < CW)
    (hW : ∀ t x v, W t x v ≤ CW * bracket v ^ (-3 : ℝ)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (x v : Vel) : slabSol d t x v ≤ 2 * CW * d := by
  have h1 := ((slabSol_spec hd hds).2.2.2.2 t ht x v).2.1
  have h2 : bracket v ^ (-3 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket'' v) (by norm_num)
  have h3 : W t x v ≤ CW := (hW t x v).trans (mul_le_of_le_one_right hCW.le h2)
  nlinarith

/-- Global conservative continuation (§5). The density clause excludes the
focusing time `t = 1`: there `ρ_f(1,·)` is unbounded near the lattice points
and infinite at them, so no finite bound `M 1` exists. -/
theorem global_continuation (hL : LocalCauchyStatement) (hA : APrioriStatement) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∃ C : ℝ, ∃ Q : ℝ → ℝ, ∀ d : ℝ, 0 < d → d ≤ ε →
    SlabFacts d → ∃ F : Gas, (∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, F t x v = slabSol d t x v) ∧
      BorelGas F ∧ Periodic F ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x v, 0 < F t x v ∧ F t x v ≤ C * d) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ z, MildLine d T F z) ∧
      (∀ t ∈ Ici (0 : ℝ), Conserved d F t) ∧
      ContinuousOn (fun p : ℝ × Vel × Vel => F p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ) ∧
      (∀ t ∈ Ici (0 : ℝ), Integrable (fun z : Vel × Vel => F t z.1 z.2 * Real.log (F t z.1 z.2)) phase) ∧
      (∀ t₀ ∈ Ici (0 : ℝ), Tendsto (fun t => ∫ z, bracket z.2 ^ 2 *
        |F t z.1 z.2 - F t₀ z.1 z.2| ∂phase) (𝓝[Ici 0] t₀) (𝓝 0)) ∧
      (∀ T : ℝ, ∀ t ∈ Icc 0 T, ∀ x v, F t x v ≤ Q T * d * B v) ∧
      (∀ T : ℝ, ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, t ≠ 1 → ∀ x,
        ρ F t x ≤ M t ∧ ∫⁻ w, ENNReal.ofReal (F t x w) ≤ ENNReal.ofReal (M t)) := by
  by_cases hΦ : FourierUniform
  swap
  · exact ⟨ε₁, ε₁_pos, le_rfl, 0, 0, fun d _ _ hS => absurd hS.fourier hΦ⟩
  obtain ⟨M₀, ε', hε', hFou⟩ := hΦ
  obtain ⟨εc, hεc, Cc, P, hc⟩ := cauchy_from_two hL hA M₀
  obtain ⟨CB, hCB, hWB⟩ := W_le_B
  obtain ⟨CW, hCW, hW⟩ := W_le_cubic
  refine ⟨min ε₁ (min ε' εc), lt_min ε₁_pos (lt_min hε' hεc), min_le_left _ _,
    max Cc (2 * CW), fun T => max (2 * CB) (P ⌈T⌉₊), ?_⟩
  intro d hd hdε hS
  have hd₁ : d ≤ ε₁ := hdε.trans (min_le_left _ _)
  have hd' : d ≤ ε' := hdε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdc : d ≤ εc := hdε.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hb, -, -, hper, hbd⟩ := slabSol_spec hd hd₁
  have h02 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hstart : StartData d M₀ (slabSol d 2) := by
    refine ⟨?_, fun x v k => hper 2 x v k, fun x v => slabSol_pos hd hd₁ h02 x v,
      fun x v => (hbd 2 h02 x v).2.1, hS.conserved 2 h02, hS.entropy 2 h02, hS.entropy_le,
      hS.log_bound, hFou d ⟨hd, hd'⟩, ?_, ?_⟩
    rotate_left
    · obtain ⟨M₁, -, hM₁⟩ := hS.density
      exact ⟨M₁ 2, fun x => hM₁ 2 h02 (by norm_num) x⟩
    · obtain ⟨C₁, hC₁⟩ := hS.profile
      exact ⟨C₁, fun x v => hC₁ 2 h02 x v⟩
    exact hS.continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨h02, mem_univ _⟩)
  obtain ⟨G, hG⟩ := hc d hd hdc (slabSol d 2) hstart
  have h2 : slabSol d 2 = G 2 := by funext x v; rw [hG.init]
  set f := slabSol d with hf_def
  set F := glued 2 f G with hF_def
  have hF1 : ∀ t, t ≤ 2 → F t = f t := fun t ht => glued_of_le ht
  have hF2 : ∀ t, 2 ≤ t → F t = G t := fun t ht => glued_of_ge h2 ht
  have hBpos : ∀ v, 0 ≤ d * B v := fun v => mul_nonneg hd.le (B_pos v).le
  refine ⟨F, fun t ht x v => by rw [hF1 t ht.2], glued_borel 2 hb hG.borel, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- periodicity
    intro t x v k
    rcases le_total t 2 with h | h
    · rw [hF1 t h]; exact hper t x v k
    · rw [hF2 t h]; exact hG.periodic t x v k
  · -- positivity and the uniform bound
    intro t ht x v
    rcases le_total t 2 with h | h
    · rw [hF1 t h]
      exact ⟨slabSol_pos hd hd₁ ⟨ht, h⟩ x v, (slabSol_le hd hd₁ hCW hW ⟨ht, h⟩ x v).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)⟩
    · rw [hF2 t h]
      exact ⟨(hG.bounds t h x v).1, (hG.bounds t h x v).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)⟩
  · -- mild lines
    intro T _ z
    have h₁ : MildLine d 2 F z :=
      (slabSol_mildLine hd hd₁ z).congr (fun s hs => (hF1 s hs.2).symm)
    rcases le_total T 2 with h | h
    · exact h₁.mono h
    · exact h₁.glue h ((hG.lines T h z).congr (fun s hs => (hF2 s hs.1).symm))
  · -- conservation
    intro t ht
    rcases le_total t 2 with h | h
    · exact (conserved_congr (hF1 t h)).mpr (hS.conserved t ⟨ht, h⟩)
    · exact (conserved_congr (hF2 t h)).mpr (hG.conserved t h)
  · -- continuity
    have hU : Ici (0 : ℝ) ×ˢ (univ : Set (Vel × Vel)) =
        Icc 0 2 ×ˢ univ ∪ Ici 2 ×ˢ univ := by
      rw [← union_prod, Icc_union_Ici_eq_Ici (by norm_num)]
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_univ)
      (isClosed_Ici.prod isClosed_univ)
    · exact hS.continuous.congr (fun p hp => by simp only [hF1 p.1 hp.1.2, hf_def])
    · exact hG.continuous.congr (fun p hp => by simp only [hF2 p.1 hp.1])
  · -- entropy
    intro t ht
    rcases le_total t 2 with h | h
    · rw [hF1 t h]; exact hS.entropy t ⟨ht, h⟩
    · rw [hF2 t h]; exact hG.entropy t h
  · -- weighted continuity
    intro t₀ ht₀
    rw [← Icc_union_Ici_eq_Ici (by norm_num : (0 : ℝ) ≤ 2), nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · by_cases h : t₀ ≤ 2
      · refine (hS.weighted t₀ ⟨ht₀, h⟩).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hF1 t ht.2, hF1 t₀ h]
      · have : 𝓝[Icc (0 : ℝ) 2] t₀ = ⊥ := by
          rw [← notMem_closure_iff_nhdsWithin_eq_bot, closure_Icc]
          exact fun hm => h hm.2
        rw [this]; exact tendsto_bot
    · by_cases h : 2 ≤ t₀
      · refine (hG.weighted t₀ h).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hF2 t ht, hF2 t₀ h]
      · have : 𝓝[Ici (2 : ℝ)] t₀ = ⊥ := by
          rw [← notMem_closure_iff_nhdsWithin_eq_bot, closure_Ici]
          exact fun hm => h hm
        rw [this]; exact tendsto_bot
  · -- the profile bound
    intro T t ht x v
    have hB0 := (B_pos v).le
    rcases le_total t 2 with h | h
    · rw [hF1 t h]
      have h1 := ((slabSol_spec hd hd₁).2.2.2.2 t ⟨ht.1, h⟩ x v).2.1
      calc slabSol d t x v ≤ 2 * d * W t x v := h1
        _ ≤ 2 * d * (CB * B v) := by gcongr; exact hWB t x v
        _ = 2 * CB * d * B v := by ring
        _ ≤ max (2 * CB) (P ⌈T⌉₊) * d * B v := by gcongr; exact le_max_left _ _
    · rw [hF2 t h]
      exact (hG.profile T t ⟨h, ht.2⟩ x v).trans (by gcongr; exact le_max_right _ _)
  · -- the density bound
    intro T
    obtain ⟨M₁, hM₁i, hM₁⟩ := hS.density
    obtain ⟨M₂, hM₂i, hM₂⟩ := hG.density T
    refine ⟨fun t => if t < 2 then M₁ t else M₂ t, ?_, ?_⟩
    · have h1 : IntegrableOn (fun t => if t < 2 then M₁ t else M₂ t) (Ico 0 2) :=
        (hM₁i.mono_set Ico_subset_Icc_self).congr_fun
          (fun t ht => by simp only [ht.2, ↓reduceIte]) measurableSet_Ico
      have h2 : IntegrableOn (fun t => if t < 2 then M₁ t else M₂ t) (Icc 2 T) :=
        hM₂i.congr_fun (fun t ht => by simp only [not_lt.mpr ht.1, ↓reduceIte])
          measurableSet_Icc
      refine (h1.union h2).mono_set (fun t ht => ?_)
      by_cases h : t < 2
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨not_lt.mp h, ht.2⟩
    · intro t ht hne x
      by_cases h : t < 2
      · simp only [h, ↓reduceIte]
        have hρ : ρ F t x = ρ f t x := by unfold ρ density; rw [hF1 t h.le]
        rw [hρ, hF1 t h.le]
        exact hM₁ t ⟨ht.1, h.le⟩ hne x
      · simp only [h, ↓reduceIte]
        have hρ : ρ F t x = ρ G t x := by unfold ρ density; rw [hF2 t (not_lt.mp h)]
        rw [hρ, hF2 t (not_lt.mp h)]
        exact hM₂ t ⟨not_lt.mp h, ht.2⟩ x

end BoltzmannBlowup.Torus
