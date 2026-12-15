module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Bilinear
public import BoltzmannBlowup.Fluid.HeatExpansion.H2LinearCore
public import BoltzmannBlowup.Fluid.HeatExpansion.H2Continuation

/-!
# H² local existence and bounded continuation

These are the local well-posedness assertions for fixed ε in §2
(`sec:regular`, `eq:approx`). `equation` uses the actual Boltzmann
collision operator on the closed weak derivative graph. `local_existence`
gives a uniform lifespan on each bounded ball, `uniqueness` gives
uniqueness of the continuous Duhamel trajectory, and `continuation`
gives an extension past a finite endpoint whenever the H² norm stays
bounded. No sign or pointwise regularity condition on the data is
required for these Hilbert-space assertions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

open scoped NNReal

/-- Free transport and the two Boltzmann collision terms on H²_x(L²_v). -/
def equation : Dynamics X where
  background := X.background
  gamma := X.gamma
  shift := X.shift
  shift_continuous := X.shift_continuous
  shift_zero := X.shift_zero
  shift_add := X.shift_add

/-- Recover the actual scaled collision integrals on representatives. -/
theorem source_rep {x : X} {f : Phase → ℝ} (h : Represents f x.val) (ε : ℝ) :
    Represents ((2 / ε^2) • linear f + ε⁻¹ • collision f f) (equation.source ε x).val :=
  ((X.background_rep h).smul _).add ((X.gamma_rep h h).smul _)

/-- Local Lipschitz continuity of the collision source on H² at fixed ε. -/
theorem locally_lipschitz (ε : ℝ) (R : ℝ≥0) :
    LipschitzOnWith (equation.lip ε R) (equation.source ε) (Metric.closedBall 0 R) :=
  equation.source_lipschitz ε R

/-- The fluctuation equation admits a continuous mild solution with a
uniform positive lifespan for arbitrary H² data in a bounded ball. -/
theorem local_existence (ε : ℝ) (R : ℝ≥0) :
    ∃ δ > (0:ℝ), ∀ (a : ℝ) (x : X), ‖x‖ ≤ R →
      ∃ u : ℝ → X, u a = x ∧ equation.Mild ε u (Icc a (a+δ)) := by
  obtain ⟨δ,hd,h⟩ := equation.local_solution ε R
  refine ⟨δ,hd,fun a x hx => ?_⟩
  obtain ⟨u,hu,hv⟩ := h a x hx
  exact ⟨u,hu,hv.mild⟩

variable {ε a b T : ℝ} {u v : ℝ → X}

/-- Strong uniqueness on the common interval. -/
theorem uniqueness (hu : equation.Mild ε u (Icc a b)) (hv : equation.Mild ε v (Icc a b))
    (he : u a = v a) : EqOn u v (Icc a b) :=
  hu.unique hv he

/-- A finite left endpoint and uniform bound give continuation past the
right endpoint of the interval. -/
theorem continuation (hu : equation.Mild ε u (Ico a T)) (ht : a < T)
    {B : ℝ} (hb : ∀ t ∈ Ico a T, ‖u t‖ ≤ B) :
    ∃ b > T, ∃ v : ℝ → X, equation.Mild ε v (Icc a b) ∧ EqOn v u (Ico a T) :=
  hu.continue_of_bounded ht hb

/-- Failure of continuation forces divergence of the full H² norm. -/
theorem blowup (hu : equation.Mild ε u (Ico a T)) (ht : a < T)
    (h : ¬ equation.Extends ε a T u) : Tendsto (fun t => ‖u t‖) (𝓝[<] T) atTop :=
  hu.blowup ht h

end BoltzmannBlowup.Fluid.H2
