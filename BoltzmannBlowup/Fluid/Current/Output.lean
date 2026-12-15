module

public import BoltzmannBlowup.Fluid.Perturb.Output
public import BoltzmannBlowup.Fluid.Classical.Basic
public import BoltzmannBlowup.Fluid.Profile

/-!
# The current and density comparison at the focus

The estimates in §6 (`eq:match`, `eq:rho`) follow by comparing the
current and density to those of the free packet multiplied by the
homogeneous attenuation factor. The density gradient comparison holds
on both branches. The current estimate uses the full first velocity
moment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Current

open Mild BoltzmannBlowup.Fluid.Regular

/-- Moment comparison for the perturbation approaching its focusing time. -/
structure Output (ε T : ℝ) (u : Field) (H F : Gas) : Prop where
  /-- The current has a smooth representative of finite X norm on each slice. -/
  mem : ∀ t ∈ Ico 0 T, MemX (current ε F t)
  /-- The error from replacing the attenuated pulse by its free counterpart
  has uniformly bounded L² spatial derivatives. -/
  gradient : ∃ C > (0 : ℝ), ∀ t ∈ Ico 0 T,
    gradNorm (current ε F t - Perturb.leading ε T t • current ε H t) ≤ C
  /-- Matching of the incoming profile in the full norm. -/
  matching : Tendsto (fun t =>
    xNorm (rescale (ell T t) (current ε F t - u t))) (𝓝[<] T) (𝓝 0)
  /-- Smooth number density before the focus. -/
  smooth : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (rho F t)
  /-- The attenuation error for the density has a smaller singularity
  than the free packet gradient. -/
  density : ∃ C > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ x i,
    |fderiv ℝ (rho F t - Perturb.leading ε T t • rho H t) x (axis i)| ≤
      C * timeScale T t ^ (-(1 : ℝ) / 16)

/-- Hypotheses supplied by the regular flow and the perturbed solution. -/
def Comparison : Prop :=
  ∀ {ε T U V B c δ a : ℝ} {u : Field} {bounded : Bool} {G : ℝ → Gas} {H F : Gas},
    0 < ε → 0 < T → T ≤ U → T ≤ V → 0 ≤ B → 0 ≤ δ →
    Profile T u → RegularFamily ε V G → a ∈ parameters ε →
    Pulse.Output ε T u bounded δ H → Perturbation ε T U B c δ bounded (G a) H F →
    Classical.Regularity ε T F → Perturb.Output ε T (G a) H F →
    Moments.Integrated T (G a) (remainder ε T (G a) H F) → Output ε T u H F

end BoltzmannBlowup.Fluid.Current
