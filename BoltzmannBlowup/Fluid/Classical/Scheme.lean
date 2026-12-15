module

public import BoltzmannBlowup.Fluid.Classical.Duhamel
public import BoltzmannBlowup.Fluid.Mild.Stability
public import BoltzmannBlowup.Fluid.Mild.Contraction

/-!
# Smooth Picard approximation with a scalar damping factor

Section 5 (`eq:control`). A known mild solution can be approximated on
any compact interval by finite collision iterates. Each step uses smooth
initial data, and the input to the collision is multiplied by a scalar
depending only on time and the step. The factor keeps the collision
inputs in the known envelope and tends to one. It preserves all phase
derivatives and all the covariance identities.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- Time-dependent scalar multiplication of a gas. -/
def scale (c : ℝ → ℝ) (F : Gas) : Gas := fun t x v => c t * F t x v

/-- One free-flight iteration of the signed equation. -/
def update (ε : ℝ) (g F : Gas) : Gas := free ε g + Mild.transportIntegral ε (Mild.signed ε F)

/-- Smoothness and rapid decay are preserved by a finite update. -/
theorem Slab.update {S : ℝ} {g F : Gas} (h : Slab S F) (ε : ℝ)
    (hg : Rapid (Function.uncurry (g 0))) : Slab S (Classical.update ε g F) := by
  have hh : Slab S (Mild.signed ε F) :=
    h.collision.scale (c := fun _ => (ε ^ 2)⁻¹) continuousOn_const
  exact (hg.free ε S).add (hh.transport ε)

/-- Smooth approximants with uniform control of the inputs to the collision
operator. The data index can be chosen separately at each step. -/
structure Scheme (ε T S : ℝ) (F : Gas) where
  /-- The smooth initial approximations. -/
  g : ℕ → Gas
  /-- Phase estimates for the data. -/
  data : Data ε T F g
  /-- Choice of smooth initial approximation at each stage. -/
  index : ℕ → ℕ
  /-- The family of time factors. -/
  factor : ℕ → ℝ → ℝ
  /-- Continuity of the factors. -/
  continuous : ∀ n, ContinuousOn (factor n) (Icc 0 S)
  /-- The factors are contractions. -/
  contraction : ∀ n t, |factor n t| ≤ 1
  /-- The Picard iterates. -/
  P : ℕ → Gas
  /-- The empty approximation. -/
  zero : P 0 = 0
  /-- The recursion. -/
  succ : ∀ n, P (n+1) = update ε (g (index n)) (scale (factor n) (P n))
  /-- At a fixed step all polynomial weights propagate. -/
  slab : ∀ n, Slab S (P n)
  /-- The inputs to the collision have a common transported envelope. -/
  weak : ∃ B : ℝ, 0 < B ∧ ∀ n, Mild.Weighted ε T S B (scale (factor n) (P n))
  /-- Uniform convergence of the approximation on the whole slab. -/
  approx : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 S, ∀ x v, |P n t x v - F t x v| ≤ η

namespace Scheme

variable {ε T S : ℝ} {F : Gas} (a : Scheme ε T S F)

/-- The input at a given stage of the construction. -/
def input (n : ℕ) := scale (a.factor n) (a.P n)

/-- The input is a rapid family. -/
theorem input_slab (n : ℕ) : Slab S (a.input n) :=
  (a.slab n).scale (a.continuous n)

/-- The signed source at a given stage. -/
def rhs (n : ℕ) := Mild.signed ε (a.input n)

/-- The right hand side is a rapid family. -/
theorem rhs_slab (n : ℕ) : Slab S (a.rhs n) :=
  (a.input_slab n).collision.scale (c := fun _ => (ε ^ 2)⁻¹) continuousOn_const

/-- Each iterate is a free evolution plus a transported source. -/
theorem advance (n : ℕ) : a.P (n+1) =
    free ε (a.g (a.index n)) + Mild.transportIntegral ε (a.rhs n) := a.succ n

/-- The factor costs nothing in a phase derivative estimate. -/
theorem input_bound (n m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) (b : View) (v : Vel) :
    ‖iteratedFDeriv ℝ m (b.pull (Function.uncurry (a.input n t)) v) 0‖ ≤
      ‖iteratedFDeriv ℝ m (b.pull (Function.uncurry (a.P n t)) v) 0‖ := by
  change ‖iteratedFDeriv ℝ m (b.pull (a.factor n t • Function.uncurry (a.P n t)) v) 0‖ ≤ _
  have hs := b.smooth_pull ((a.slab n).smooth t ht) v
  rw [b.pull_smul, iteratedFDeriv_const_smul_apply (hs.of_le (by simp)).contDiffAt,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (a.contraction n t)

end Scheme

/-- The known solution is unchanged by a full update with its own data. -/
theorem update_solution {ε T U B : ℝ} {F : Gas} (h : Mild.Solution ε T U B F)
    {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) : update ε F F t x v = F t x v := by
  let y := freeX ε (-t) x v
  have he : freeX ε t y v = x := by
    unfold y
    rw [Mild.freeX_add, add_neg_cancel, Mild.freeX_zero]
  have ha := h.mild t ht y v
  rw [he] at ha
  refine Eq.trans ?_ ha.symm
  change F 0 y v + Mild.transportIntegral ε (Mild.signed ε F) t x v = _
  congr 1
  rw [← he, Mild.transportIntegral_line]
  rfl

end BoltzmannBlowup.Fluid.Classical
