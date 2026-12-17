module

public import Boltzmann.Limit.Identify
public import Boltzmann.Data.Transport
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Passage of the initial condition and phase bounds to the limit

The first and third estimates in `eq:uniform`, in phase coordinates, are
the order-zero case of `eq:approx` after adjusting the constants. These
bounds pass to the limit with the very same constants. This also gives
the global bounds required for the compactness step.

Equation (4.6) (`eq:uniform`). See `PhaseConverges.approximation` and
`compactness_of_approximation`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter Topology
open scoped ContDiff

variable {F : ℕ → Gas} {f g : Gas} {p ε : ℝ} {C : ℕ → ℝ}

/-- All phase bounds persist after selection of any subsequence. -/
theorem PhaseBounds.comp (h : PhaseBounds F) (φ : ℕ → ℕ) : PhaseBounds (F ∘ φ) where
  smooth n := h.smooth (φ n)
  bound j := by
    obtain ⟨B, hB⟩ := h.bound j
    exact ⟨B, fun n => hB (φ n)⟩

/-- Since `W ≤ 1`, the uniform weighted bounds give global phase bounds. -/
theorem phaseBounds_of_approximation (hp : 0 ≤ p) (hε : 0 < ε)
    (hs : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, ContDiff ℝ ∞
      (fun z : Vel × Vel => F n t z.1 z.2))
    (ha : ∀ n, Approximation p ε 0 C (F n) g) : PhaseBounds F where
  smooth := hs
  bound j := by
    refine ⟨|C j * ε|, ?_⟩
    intro n t ht x v
    have hb := ((ha n).bounds hε le_rfl j ht x v).1
    rw [slabD_zero, pow_zero, mul_one] at hb
    exact hb.trans <| (mul_le_mul_of_nonneg_right (le_abs_self _) (W_pos p t x v).le).trans <|
      mul_le_of_le_one_right (abs_nonneg _) (W_le_one hp t x v)

/-- Convergence of each tensor at a fixed spacetime point, including at the focus. -/
theorem PhaseConverges.phase_at (h : PhaseConverges F f) (j : ℕ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    Tendsto (fun n => phaseD j (F n) t x v) atTop (𝓝 (phaseD j f t x v)) :=
  (h j).tendsto_at (a := (t, x, v)) ⟨ht, mem_univ _⟩

/-- Locally uniform convergence of the scalar solutions. -/
theorem PhaseConverges.locallyUniformly (h : PhaseConverges F f) :
    TendstoLocallyUniformlyOn
      (fun n (z : ℝ × Vel × Vel) => F n z.1 z.2.1 z.2.2)
      (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) atTop
      (Icc (0 : ℝ) 2 ×ˢ univ) :=
  (continuousMultilinearCurryFin0 ℝ (Vel × Vel) ℝ).isometry.uniformContinuous
    |>.comp_tendstoLocallyUniformlyOn (h 0)

/-- Pointwise convergence on the entire closed slab. -/
theorem PhaseConverges.pointwise (h : PhaseConverges F f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    Tendsto (fun n => F n t x v) atTop (𝓝 (f t x v)) :=
  h.locallyUniformly.tendsto_at (a := (t, x, v)) ⟨ht, mem_univ _⟩

/-- Nonnegativity passes to the limit, also at the focus. -/
theorem PhaseConverges.nonneg (h : PhaseConverges F f)
    (hn : ∀ n, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ F n t x v) :
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v :=
  fun t ht x v => ge_of_tendsto (h.pointwise t ht x v) (.of_forall fun n => hn n t ht x v)

/-- A common datum is preserved pointwise. -/
theorem PhaseConverges.initial (h : PhaseConverges F f) {g₀ : Vel → Vel → ℝ}
    (hi : ∀ n x v, F n 0 x v = g₀ x v) : ∀ x v, f 0 x v = g₀ x v := by
  intro x v
  exact tendsto_nhds_unique (h.pointwise 0 (by norm_num) x v)
    (tendsto_const_nhds.congr' (.of_forall fun n => (hi n x v).symm))

/-- Phase differentiation commutes with subtraction on smooth slices. -/
theorem phaseD_sub_of_contDiff {t : ℝ}
    (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2))
    (hg : ContDiff ℝ ∞ (fun z : Vel × Vel => g t z.1 z.2)) (j : ℕ) (x v : Vel) :
    phaseD j (f - g) t x v = phaseD j f t x v - phaseD j g t x v := by
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  exact iteratedFDeriv_sub_apply (i := j) (x := (x, v))
    (hf.of_le hj).contDiffAt (hg.of_le hj).contDiffAt

/-- The approximation estimate of time order zero is closed under phase convergence. -/
theorem PhaseConverges.approximation (h : PhaseConverges F f) (hF : PhaseBounds F)
    (hf : PhaseRegular 0 f)
    (hg : ∀ t ∈ Icc (0 : ℝ) 2, ContDiff ℝ ∞ (fun z : Vel × Vel => g t z.1 z.2))
    (ha : ∀ n, Approximation p ε 0 C (F n) g) : Approximation p ε 0 C f g := by
  intro i hi j t ht x v
  have hsub (u : Gas) (hu : ContDiff ℝ ∞ (fun z : Vel × Vel => u t z.1 z.2)) :=
    phaseD_sub_of_contDiff hu (hg t ht) j x v
  have hs := hf.phase 0 le_rfl t ht
  rw [slabD_zero] at hs
  rw [Nat.eq_zero_of_le_zero hi, slabD_zero, slabD_zero, hsub f hs]
  have hl := h.phase_at j ht x v
  apply le_of_tendsto (hl.norm.add (((hl.sub_const (phaseD j g t x v)).norm).const_mul ε⁻¹))
  refine .of_forall fun n => ?_
  have hn := ha n 0 le_rfl j t ht x v
  rw [slabD_zero, slabD_zero, hsub (F n) (hF.smooth n t ht)] at hn
  exact hn

/-- Compactness and passage of `eq:approx` at time order zero for nonnegative
approximants with common initial datum `g 0`. -/
theorem compactness_of_approximation (hp : 0 ≤ p) (hε : 0 < ε)
    (hs : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, ContDiff ℝ ∞
      (fun z : Vel × Vel => F n t z.1 z.2))
    (hg : ∀ t ∈ Icc (0 : ℝ) 2, ContDiff ℝ ∞ (fun z : Vel × Vel => g t z.1 z.2))
    (hn : ∀ n, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ F n t x v)
    (hi : ∀ n x v, F n 0 x v = g 0 x v)
    (ha : ∀ n, Approximation p ε 0 C (F n) g) (hT : TransportBounds F) :
    ∃ (φ : ℕ → ℕ) (f : Gas), StrictMono φ ∧ PhaseConverges (F ∘ φ) f ∧
      PhaseRegular 0 f ∧ Approximation p ε 0 C f g ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v) ∧ (∀ x v, f 0 x v = g 0 x v) := by
  have hF := phaseBounds_of_approximation hp hε hs ha
  obtain ⟨φ, f, hφ, hf, hconv⟩ := hF.subsequence hT.increments
  exact ⟨φ, f, hφ, hconv, hf, hconv.approximation (hF.comp φ) hf hg (fun n => ha (φ n)),
    hconv.nonneg (fun n => hn (φ n)), hconv.initial (fun n => hi (φ n))⟩

end Boltzmann
