module

public import Boltzmann.Angular.Area.Symmetrisation
public import Boltzmann.ChallengeStatement.Angle

/-!
# The unfolded collision integral on velocity space times the unit sphere

Section 1, `eq:boltz` (1.1), first introduces a differential cross section
`b(cos θ)` on the full sphere. The two poles have zero surface area.
We set the cross section to zero there. At positive truncation height
h we keep h ≤ θ ≤ π − h, corresponding to θ ≥ h after folding.

`Q` is the signed product integral for this kernel. `Finite` requires
absolute integrability of the gain and loss. `Value` selects either
the full integral or the limit of symmetric truncations.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Spherical
open MeasureTheory Set Filter Topology
open scoped ENNReal Real RealInnerProductSpace

/-- The original angular kernel is nonnegative on the open cosine interval. -/
def Nonnegative (b : ℝ → ℝ) : Prop :=
  ∀ c ∈ Ioo (-1 : ℝ) 1, 0 ≤ b c

/-- The folded density β, including the azimuthal factor of 2π. -/
def density (b : ℝ → ℝ) (θ : ℝ) : ℝ :=
  2 * π * (b (Real.cos θ) + b (-Real.cos θ)) * Real.sin θ

/-- The physical angle measure restricted to angles at least h. -/
def polarMeasure (b : ℝ → ℝ) (h : ℝ) : Measure ℝ :=
  (BoltzmannChallenge.angular (density b)).restrict (Ici h)

/-- Remove both polar caps of opening h. At height zero only the poles are omitted. -/
def cut (b : ℝ → ℝ) (h : ℝ) : ℝ → ℝ :=
  {c | c ∈ Ioo (-1 : ℝ) 1 ∧ |c| ≤ Real.cos h}.indicator b

/-- Measurability of the original kernel after discarding the two polar caps. -/
theorem measurable_cut {b : ℝ → ℝ} (hb : Measurable b) (h : ℝ) : Measurable (cut b h) :=
  hb.indicator (measurableSet_Ioo.inter (measurableSet_le continuous_id.abs.measurable measurable_const))

/-- The cut kernel is nonnegative everywhere, including outside the cosine interval. -/
theorem cut_nonneg {b : ℝ → ℝ} (hb : Nonnegative b) (h c : ℝ) : 0 ≤ cut b h c := by
  unfold cut
  by_cases ha : c ∈ {x | x ∈ Ioo (-1 : ℝ) 1 ∧ |x| ≤ Real.cos h}
  · rw [indicator_of_mem ha]
    exact hb c ha.1
  · rw [indicator_of_notMem ha]

/-- The direction variable σ of (1.1). -/
abbrev Direction := ↥(Metric.sphere (0 : Vel) 1)

/-- Lebesgue measure in w times surface area in σ. -/
def events : Measure (Vel × Direction) :=
  (volume : Measure Vel).prod (volume : Measure Vel).toSphere

/-- The kernel for the collision of v with w at direction σ. -/
def weight (γ : ℝ) (b : ℝ → ℝ) (h : ℝ) (v w σ : Vel) : ℝ :=
  ‖v - w‖ ^ γ * cut b h ⟪NormedSpace.normalize (v - w), σ⟫

/-- The quadratic gain minus loss, without its kernel. -/
def jump (f : Vel → ℝ) (v w σ : Vel) : ℝ :=
  f (postW v w σ) * f (postV v w σ) - f w * f v

/-- The sum of absolute values of gain and loss, without its kernel. -/
def size (f : Vel → ℝ) (v w σ : Vel) : ℝ :=
  |f (postW v w σ) * f (postV v w σ)| + |f w * f v|

/-- Absolute convergence of the separate gain and loss in the product measure. -/
def Finite (γ : ℝ) (b : ℝ → ℝ) (h : ℝ) (f : Vel → ℝ) (v : Vel) : Prop :=
  Integrable (fun z : Vel × Direction =>
    weight γ b h v z.1 z.2.val * size f v z.1 z.2.val) events

/-- The signed Boltzmann integral over ℝ³ × S², with differential cross section b. -/
def Q (γ : ℝ) (b : ℝ → ℝ) (h : ℝ) (f : Vel → ℝ) (v : Vel) : ℝ :=
  ∫ z : Vel × Direction, weight γ b h v z.1 z.2.val * jump f v z.1 z.2.val ∂events

/-- The full cutoff integral or the limit of symmetric angular truncations. -/
def Value (γ : ℝ) (N : Bool) (b : ℝ → ℝ) (f : Vel → ℝ) (v : Vel) (q : ℝ) : Prop :=
  if N then
    (∀ h ∈ Ioc (0 : ℝ) (π / 2), Finite γ b h f v) ∧
      Tendsto (fun h => Q γ b h f v) (𝓝[>] 0) (𝓝 q)
  else Finite γ b 0 f v ∧ Q γ b 0 f v = q

/-- Equality of the two angular integrals for nonnegative even observables. -/
def AngularIdentity (b : ℝ → ℝ) (h : ℝ) : Prop :=
  ∀ u : Vel, u ≠ 0 → ∀ F : Vel → ℝ≥0∞, Measurable F → Function.Even F →
    (∫⁻ σ : Direction, ENNReal.ofReal (cut b h ⟪NormedSpace.normalize u, σ.val⟫) *
      F σ.val ∂(volume : Measure Vel).toSphere) =
    ∫⁻ θ, ∫⁻ ω, F (BoltzmannChallenge.direction u θ ω) ∂azimuth u ∂polarMeasure b h

/-- Equality of the two signed angular integrals for continuous even observables. -/
def SignedIdentity (b : ℝ → ℝ) (h : ℝ) : Prop :=
  ∀ u : Vel, u ≠ 0 → ∀ F : Vel → ℝ, Continuous F → Function.Even F →
    (∫ σ : Direction, cut b h ⟪NormedSpace.normalize u, σ.val⟫ *
      F σ.val ∂(volume : Measure Vel).toSphere) =
    ∫ θ, ∫ ω, F (BoltzmannChallenge.direction u θ ω) ∂azimuth u ∂polarMeasure b h

/-- Equality of the full collision-value predicates at every velocity. -/
def Agreement (γ : ℝ) (N : Bool) (b : ℝ → ℝ) : Prop :=
  ∀ f : Vel → ℝ, Continuous f → ∀ v q,
    Value γ N b f v q ↔ BoltzmannChallenge.CollisionValue γ N (density b) f v q

end Boltzmann.Spherical
