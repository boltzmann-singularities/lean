module

public import Boltzmann.Equation
public import Boltzmann.Data.Statements
public import Boltzmann.Data.RapidDef
public import Boltzmann.Geometry.IntegralBound

/-!
# Theorems of the manuscript

Theorem 1 (`theo:main`, (1.1)–(1.4)) is `FocusingTheorem`.
`Focusing` gives its assertion for one set of parameters. In
particular the constants in (1.3) and (1.4) are quantified before
the amplitude. The threshold in u is allowed to depend on ε.

`Additional` records the conclusions immediately following the
theorem and the uniqueness statement of §6. `SchwartzApproximation`
is the final corollary in §6, with estimates uniform in both R and ε.
The use of `IntegralBound` includes absolute integrability explicitly.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter Geometry
open scoped ContDiff

/-- Conservation of one velocity observable on the closed time interval,
including absolute convergence of all the moments being compared. -/
def Conserves (f : Gas) (ψ : Vel → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 2, Integrable (fun z : Vel × Vel => ψ z.2 * f t z.1 z.2) ∧
    moment ψ f t = moment ψ f 0

/-- The three conservation laws of Theorem 1(i). -/
structure Conservative (f : Gas) : Prop where
  /-- Mass. -/
  mass : Conserves f (fun _ => 1)
  /-- Each Cartesian component of momentum. -/
  momentum : ∀ i : Fin 3, Conserves f (fun v => v i)
  /-- Twice the kinetic energy. -/
  energy : Conserves f (fun v => ‖v‖ ^ 2)

/-- The uniform spatial second moment and absolute entropy bounds of Theorem 1(i). -/
def IntegralEstimates (f : Gas) : Prop :=
  ∃ B D : ℝ, ∀ t ∈ Icc (0 : ℝ) 2,
    IntegralBound (fun z : Vel × Vel => ‖z.1‖ ^ 2 * f t z.1 z.2) B volume ∧
    IntegralBound (fun z : Vel × Vel => f t z.1 z.2 * |Real.log (f t z.1 z.2)|) D volume

/-- Uniform bounds for the local mass and kinetic energy densities. -/
def DensityEstimates (f : Gas) : Prop :=
  ∃ B D : ℝ, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x,
    IntegralBound (f t x) B volume ∧ IntegralBound (fun v => ‖v‖ ^ 2 * f t x v) D volume

/-- Positive analytic initial data as in (1.2). -/
def AnalyticData (p ε : ℝ) : Prop :=
  (∀ x v, 0 < datum p ε x v) ∧
    AnalyticOnNhd ℝ (fun z : Vel × Vel => datum p ε z.1 z.2) univ

/-- All clauses of Theorem 1 for a common solution and the specified constants. -/
structure FocusingSolution (p γ s : ℝ) {N : Bool} (L : AngularLaw s N)
    (ε δ c C : ℝ) (A : ℕ → ℝ) (f : Gas) : Prop where
  /-- Distributional solution from the given analytic datum, classical off the focus. -/
  solves : Solves γ L.μ (datum p ε) f
  /-- Part (i), strict positivity off the focusing time. -/
  positive : ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v, 0 < f t x v
  /-- Part (i), joint smoothness including one-sided derivatives at the endpoints. -/
  smooth : SmoothOffFocus f
  /-- Part (i), mass, momentum and energy. -/
  conservative : Conservative f
  /-- Part (i), the remaining two uniform integrals. -/
  integrals : IntegralEstimates f
  /-- Part (ii), existence and joint continuity of all asserted derivatives. -/
  regular : PhaseRegular (k p γ s) f
  /-- Part (ii), the two summands of (1.3), `eq:approx`. -/
  approximation : Approximation p ε (k p γ s) A f (free p ε)
  /-- Part (ii), continuity in every nonnegative Sobolev order. -/
  sobolev : ∀ a : ℝ, 0 ≤ a → ContinuousSobolev a f
  /-- Part (iii), negative sign and both bounds in (1.4), `eq:blow`. -/
  blowup : Blowup (alpha p γ s) (nu N s) (k p γ s) ε δ c C f

/-- Theorem 1 for fixed p and a fixed kernel. The order-dependent bounds,
the radius of the ball, and the constants in the signed estimate are all
chosen before ε. -/
def Focusing (p γ s : ℝ) {N : Bool} (L : AngularLaw s N) : Prop :=
  ∃ ε₀ δ c C : ℝ, ∃ A : ℕ → ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧
    (∀ j, 0 < A j) ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀, AnalyticData p ε ∧
      ∃ f : Gas, FocusingSolution p γ s L ε δ c C A f

/-- Theorem 1, simultaneously for the two classes of folded angular laws. -/
def FocusingTheorem : Prop :=
  ∀ (p γ s : ℝ) (N : Bool), Parameters p γ s N → ∀ L : AngularLaw s N, Focusing p γ s L

/-- The further conclusions of §§1 and 6 concerning this same solution. -/
structure Additional (p γ s : ℝ) {N : Bool} (L : AngularLaw s N) (ε : ℝ) (f : Gas) : Prop where
  /-- Local mass and energy remain bounded, including at the focus. -/
  densities : DensityEstimates f
  /-- If k ≥ 1 the equation holds classically also at the focusing time. -/
  through : 1 ≤ k p γ s → ∀ x v, ClassicalAt γ L.μ f 2 1 x v
  /-- Uniqueness in the class of continuous weighted competitors in §6. -/
  unique : UniqueSolution p γ L.μ N (datum p ε) f

/-- The full small-data assertion with a single amplitude threshold
for existence and uniqueness. -/
def FocusingWithUniqueness (p γ s : ℝ) {N : Bool} (L : AngularLaw s N) : Prop :=
  ∃ ε₀ δ c C : ℝ, ∃ A : ℕ → ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧
    (∀ j, 0 < A j) ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀, AnalyticData p ε ∧
      ∃ f : Gas, FocusingSolution p γ s L ε δ c C A f ∧ Additional p γ s L ε f

/-- Corollary of §6. The sharp rate holds as R → ∞ with the threshold
uniform in the small amplitude. F is indexed first by R and then by ε. -/
def SchwartzApproximation (p γ s : ℝ) {N : Bool} (L : AngularLaw s N) : Prop :=
  ∃ ε₀ c C : ℝ, ∃ F : ℝ → ℝ → Gas, 0 < ε₀ ∧ 0 < c ∧ 0 < C ∧
    (∀ R : ℝ, 2 ≤ R → ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      Solves γ L.μ (truncated p ε R 0) (F R ε) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Vel × Vel => F R ε z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ) ∧
      Rapid (F R ε) (fun _ x v => 1 + ‖x‖ + ‖v‖)) ∧
    (∀ a : ℝ, 0 ≤ a → ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, 2 ≤ R → ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ContinuousSobolev a (F R ε) ∧
      ∀ t ∈ Icc (0 : ℝ) 2, phaseNorm a (fun z => F R ε t z.1 z.2) ≤ B * ε) ∧
    (∀ᶠ R : ℝ in atTop, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      c * ε ^ 2 * rate (alpha p γ s) (nu N s) (1 / R) ≤
        -timeD (k p γ s + 1) (F R ε) (1 - 1 / R) 0 0 ∧
        -timeD (k p γ s + 1) (F R ε) (1 - 1 / R) 0 0 ≤
          C * ε ^ 2 * rate (alpha p γ s) (nu N s) (1 / R))

end Boltzmann
