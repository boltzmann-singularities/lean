module

public import BoltzmannBlowup.Fluid.Mild.Basic

/-!
# Higher regularity of the focused solution

Section 5 (`eq:control`, `eq:data`). On the shorter interval the stronger
envelope propagates for the solution and the commuting derivatives. We
record local integrable domination of all the phase derivatives with two
velocity moments. The preparation uses the smooth finite approximations
of the free pulse.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- Smooth velocity similarities through the identity with a phase parameter. -/
structure Motion where
  /-- Linear part. -/
  A : Phase → Vel →L[ℝ] Vel
  /-- Translation. -/
  b : Phase → Vel
  /-- Positive scale. -/
  r : Phase → ℝ
  /-- Smooth dependence of the linear part. -/
  smoothA : ContDiff ℝ ∞ A
  /-- Smooth dependence of the translation. -/
  smoothb : ContDiff ℝ ∞ b
  /-- Smooth dependence of the scale. -/
  smoothr : ContDiff ℝ ∞ r
  /-- The scale stays positive. -/
  pos : ∀ p, 0 < r p
  /-- The linear part is a dilation followed by an orthogonal transformation. -/
  similar : ∀ p, ∃ O : Vel ≃ₗᵢ[ℝ] Vel, ∀ w, A p w = r p • O w
  /-- Initial linear part. -/
  A_zero : A 0 = ContinuousLinearMap.id ℝ Vel
  /-- Initial shift. -/
  b_zero : b 0 = 0
  /-- Initial scale. -/
  r_zero : r 0 = 1

namespace Motion

/-- Coordinates for the perturbation from the identity, in the parametrisation
of the data estimates. -/
def coordinates (a : Motion) (p : Phase) : Pulse.Param :=
  (a.A p - ContinuousLinearMap.id ℝ Vel,a.b p)

/-- A family of motions with uniformly bounded derivatives up to order `m`
at the identity. -/
structure Tame (a : Motion) (m : ℕ) (M : ℝ) : Prop where
  /-- Coefficient bounds for composition with the initial data. -/
  parameters : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i a.coordinates 0‖ ≤ M
  /-- Bounds on the derivatives of the cubic Jacobian. -/
  jacobian : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun p => a.r p ^ 3) 0‖ ≤ M

end Motion

/-- The stronger weight W* on a closed subinterval before the focus. -/
def weight (ε T t : ℝ) (x v : Vel) : ℝ :=
  narrow ε T decayP t x v + bracket v ^ (-(11 : ℝ) / 2)

/-- Spatial and velocity derivatives of a gas, of order `m`. -/
def jet (m : ℕ) (F : Gas) (t : ℝ) : Phase → Phase [×m]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ m (Function.uncurry (F t))

/-- Joint and phase regularity on the pre-focusing interval. -/
structure Regularity (ε T : ℝ) (F : Gas) : Prop where
  /-- The time derivative is one-sided at the initial point. -/
  joint : ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Ico 0 T ×ˢ univ)
  /-- Unrestricted phase smoothness at every time. -/
  phase : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (Function.uncurry (F t))
  /-- All phase derivatives are jointly continuous. -/
  continuous : ∀ m : ℕ, ContinuousOn (Function.uncurry (jet m F)) (Ico 0 T ×ˢ univ)
  /-- The cost of `m` phase derivatives is at most `m` powers of position. -/
  bound : ∀ m : ℕ, ∀ S ∈ Ico 0 T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ x v,
    ‖jet m F t (x,v)‖ ≤ C * bracket x ^ m * weight ε T t x v
  /-- An integrable majorant with two moments locally in time and space. -/
  moments : ∀ m : ℕ, ∀ S ∈ Ico 0 T, ∀ R : ℝ, ∃ b : Vel → ℝ, Integrable b ∧
    ∀ t ∈ Icc 0 S, ∀ x v : Vel, ‖x‖ ≤ R → bracket v ^ 2 * ‖jet m F t (x,v)‖ ≤ b v

/-- Rapid velocity decay of all phase derivatives. -/
structure Rapid (f : Phase → ℝ) : Prop where
  /-- Phase smoothness. -/
  smooth : ContDiff ℝ ∞ f
  /-- Uniform boundedness with polynomial velocity weights. -/
  bound : ∀ m k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
    bracket z.2 ^ k * ‖iteratedFDeriv ℝ m f z‖ ≤ C

/-- A family smooth in phase, rapidly decaying in velocity, with joint continuity. -/
structure Slab (S : ℝ) (F : Gas) : Prop where
  /-- Phase smoothness. -/
  smooth : ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (Function.uncurry (F t))
  /-- Rapid velocity decay uniformly on the slab. -/
  bound : ∀ m k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ z : Phase,
    bracket z.2 ^ k * ‖iteratedFDeriv ℝ m (Function.uncurry (F t)) z‖ ≤ C
  /-- Joint continuity, including at both endpoints. -/
  continuous : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Icc 0 S ×ˢ univ)

/-- Admissible smooth approximants of the initial slice. -/
structure Data (ε T : ℝ) (F : Gas) (g : ℕ → Gas) : Prop where
  /-- Every finite approximation has rapid velocity decay. -/
  rapid : ∀ n, Rapid (Function.uncurry (g n 0))
  /-- Convergence in the transported envelope. -/
  approx : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ x v,
    |g n 0 x v - F 0 x v| ≤ η * envelope ε T 0 x v
  /-- Uniform control of ordinary derivatives. -/
  ordinary : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n x v,
    ‖jet m (g n) 0 (x,v)‖ ≤ C * bracket x ^ m * weight ε T 0 x v
  /-- Uniform control of derivatives under simultaneous rotations, dilations
  and shifts of the velocity. -/
  joint : ∀ m : ℕ, ∀ {M : ℝ}, 1 ≤ M → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n (a : Motion), a.Tame m M → ∀ x v,
      ‖iteratedFDeriv ℝ m (Pulse.transform ε T (g n) x v ∘ a.coordinates) 0‖ ≤
        C * weight ε T 0 x v

/-- Classical regularity for any mild solution with the prescribed smooth
preparation and a transported envelope bound. -/
def Propagation : Prop :=
  ∀ {ε T U B : ℝ} {F : Gas} {g : ℕ → Gas}, 0 < ε → 0 < T → T ≤ U → 0 ≤ B →
    Mild.Solution ε T U B F → Data ε T F g → Regularity ε T F

/-- Classical regularity for compensated pulse perturbations. -/
def PerturbationRegularity : Prop :=
  ∀ {ε T T' U B c δ δ' a : ℝ} {bounded : Bool} {u w : Field} {G : ℝ → Gas} {H F : Gas},
    0 < ε → 0 < T → T ≤ U → 0 ≤ T' → 0 ≤ B →
    Regular.Background ε T T' δ' u G → a ∈ Regular.parameters ε →
    Pulse.Output ε T w bounded δ H → Mild.Perturbation ε T U B c δ bounded (G a) H F →
    Regularity ε T F

end BoltzmannBlowup.Fluid.Classical
