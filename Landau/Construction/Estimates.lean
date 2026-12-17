module

public import Landau.Diffusion.Average
public import Landau.Linear.Definitions

/-!
# The estimates required of the constructed solution

Section 3, equations (3.1)–(3.2) (`eq:norm`, `eq:rhs`). The time derivative
of a word below is taken with its spatial directions *fixed*. The
commutator due to a moving word is treated separately in the estimates
for the approximations. The constants are a sequence, so that a single
choice can be used for the whole family of small amplitudes.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace Landau

/-- The better of the two bounds in (3.2), used in different time ranges. -/
def Rate (s : ℝ) (v : Vel) : ℝ :=
  min (Lambda s ^ (1 / 4 : ℝ))
    (bracket v ^ (-(1 / 2 : ℝ)) * (1 + s ^ (-(1 / 2 : ℝ))))

/-- Unit-amplitude initial profile as a function on phase space. -/
def initial (q : Phase) : ℝ := P q.1 q.2

/-- The data, equation and quantitative estimates for the moving solution of §3.
This is an intermediate property of a given g. Its definition alone asserts
no existence. -/
structure Controlled (ε : ℝ) (C : ℕ → ℝ) (g : ℝ → Phase → ℝ) : Prop where
  /-- Positive amplitude. -/
  pos : 0 < ε
  /-- Amplitudes are restricted to the unit interval. -/
  small : ε ≤ 1
  /-- Harmless normalisation of the estimates. -/
  one_le : ∀ k, 1 ≤ C k
  /-- Initial value in (2.1). -/
  initial_eq : g 0 = initial
  /-- Pointwise lower bound obtained from the bootstrap. -/
  lower : ∀ t ∈ Ico (0 : ℝ) 1, ∀ q : Phase, P q.1 q.2 / 2 ≤ g t q
  /-- Spatial regularity on pre-focusing time slices. -/
  smooth : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (g t)
  /-- Joint continuity of all spatial derivatives up to the initial time. -/
  joint : ∀ T ∈ Ico (0 : ℝ) 1, Linear.SpatiallySmooth 0 T g
  /-- Absolute convergence of the matrix in the moving equation. -/
  potential : ∀ t ∈ Ico (0 : ℝ) 1, ∀ q, HasPotential (g t ∘ shift (1 - t) q)
  /-- Low derivatives of the difference from the datum in (3.1). -/
  close : ∀ t ∈ Ico (0 : ℝ) 1, NormBound 2 (1 - t) (C 2 * ε) (g t - initial)
  /-- All-order bound in (3.1). -/
  norm : ∀ k t, t ∈ Ico (0 : ℝ) 1 → NormBound k (1 - t) (C k) (g t)
  /-- The equation differentiated in the fixed spatial directions at scale a.
  The empty word gives (2.1) itself. -/
  dt : ∀ {n : ℕ} (I : Word n) (a t : ℝ), t ∈ Ico (0 : ℝ) 1 → ∀ q : Phase,
    HasDerivWithinAt (fun r => mixed I a (g r) q)
      (mixed I a (movingRhs ε (1 - t) (g t)) q) (Ico 0 1) t
  /-- Quantitative control of the differentiated right-hand side (3.2). -/
  rhs : ∀ {n : ℕ} (I : Word n) (t : ℝ), t ∈ Ico (0 : ℝ) 1 → ∀ q : Phase,
    |mixed I (1 - t) (movingRhs ε (1 - t) (g t)) q| ≤
      C n * ε * weight (wCount I) (1 - t) q.1 q.2 * Rate (1 - t) q.2

/-- The equation tested with no spatial derivatives. -/
theorem Controlled.equation {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    HasDerivWithinAt (fun r => g r q) (movingRhs ε (1 - t) (g t) q) (Ico 0 1) t := by
  simpa only [mixed, iteratedFDeriv_zero_apply] using hg.dt (n := 0) Fin.elim0 1 t ht q

end Landau
