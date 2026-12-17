module

public import Landau.Conservation.Decay
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The velocity pair in the entropy identity

Section 4.1 of Theorem 1 (`theo:main`). The logarithmic derivative is
written in coordinates, using the same Fréchet derivatives as in the
collision operator. We integrate `entropyPair` over the two velocities
and include the symmetry factor 1/2 outside that integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau

/-- The velocity score ∇ᵥ log h for a positive density. -/
def logVelocity (h : Vel → ℝ) (v : Vel) : Vel :=
  WithLp.toLp 2 fun i => Conservation.first h i v / h v

/-- Coordinate form of the score. -/
@[simp] theorem logVelocity_apply (h : Vel → ℝ) (v : Vel) (i : Fin 3) :
    logVelocity h v i = Conservation.first h i v / h v := rfl

/-- The production of entropy by a pair, before the symmetry factor. -/
def entropyPair (h : Vel → ℝ) (z : Vel × Vel) : ℝ :=
  h z.1 * h z.2 * form (K (z.1 - z.2))
    (logVelocity h z.1 - logVelocity h z.2) (logVelocity h z.1 - logVelocity h z.2)

/-- Dissipation is pointwise nonnegative for nonnegative densities. -/
theorem entropyPair_nonneg {h : Vel → ℝ} (hh : ∀ v, 0 ≤ h v) (z : Vel × Vel) :
    0 ≤ entropyPair h z :=
  mul_nonneg (mul_nonneg (hh _) (hh _)) (form_K_nonneg _ _)

/-- The local entropy dissipation for a fixed velocity slice. -/
def localDissipation (h : Vel → ℝ) : ℝ :=
  (∫ z, entropyPair h z ∂volume.prod volume) / 2

/-- The three-fold velocity and space integral in the entropy identity. -/
def dissipation (F : Phase → ℝ) : ℝ :=
  ∫ x : Vel, localDissipation (fun v => F (x,v))

/-- Local analytic conditions under which the logarithm can be used as
a collision test function. The constants may depend on time and position. -/
structure Conservation.EntropySlice (h : Vel → ℝ) : Prop extends Conservation.Slice h where
  /-- Everywhere positive velocity slice. -/
  pos : ∀ v, 0 < h v
  /-- At most quadratic growth of the logarithm. -/
  log_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ v, |Real.log (h v)| ≤ A * bracket v ^ 2
  /-- At most quadratic growth of each logarithmic derivative. -/
  grad_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ v i, |Conservation.first h i v / h v| ≤ A * bracket v ^ 2

end Landau
