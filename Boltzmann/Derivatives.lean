module

public import Boltzmann.Conventions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Time and phase derivatives on the slab

For `eq:approx` (1.3) and `eq:blow`, `slabD` includes the one-sided endpoint
derivatives, and `timeD` is convenient in the interior. The phase variables
are kept together for the Fréchet derivative in `phaseD`. We use its
operator norm, equivalent in finite dimension to taking all partials.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Filter Topology

/-- Time derivative at fixed phase point. -/
def timeD (i : ℕ) (f : Gas) : Gas := fun t x v => iteratedDeriv i (fun a => f a x v) t

/-- Time derivative within the closed time interval. -/
def slabD (i : ℕ) (f : Gas) : Gas :=
  fun t x v => iteratedDerivWithin i (fun a => f a x v) (Icc 0 2) t

/-- Joint phase derivative at a given time. -/
def phaseD (j : ℕ) (f : Gas) (t : ℝ) (x v : Vel) :=
  iteratedFDeriv ℝ j (fun z : Vel × Vel => f t z.1 z.2) (x, v)

/-- No differentiation leaves the profile unchanged. -/
@[simp] theorem timeD_zero (f : Gas) : timeD 0 f = f := by
  funext t x v
  simp [timeD]

/-- The order-zero slab derivative is independent of the interval. -/
@[simp] theorem slabD_zero (f : Gas) : slabD 0 f = f := by
  funext t x v
  simp [slabD]

/-- Agreement at points of ambient smoothness. -/
theorem slabD_eq_timeD {i : ℕ} {f : Gas} {t : ℝ} {x v : Vel} (ht : t ∈ Icc (0 : ℝ) 2)
    (hf : ContDiffAt ℝ i (fun a => f a x v) t) : slabD i f t x v = timeD i f t x v :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2)) hf ht

/-- Norm at phase order zero. -/
@[simp] theorem norm_phaseD_zero (f : Gas) (t : ℝ) (x v : Vel) :
    ‖phaseD 0 f t x v‖ = |f t x v| := by
  simp [phaseD, norm_iteratedFDeriv_zero]

end Boltzmann
