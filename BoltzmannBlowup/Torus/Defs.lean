module

public import BoltzmannBlowup.Comparison.Data
public import BoltzmannBlowup.Mild.Map

/-!
# The periodic box: notation

Notation for *Finite-time singularities for the Boltzmann equation in the
periodic box* (manuscript `manuscript/Boltzmann-singularity-periodic.tex`):
the equation `eq:boltz` (1.1), the datum `eq:data` (1.2), the weights
`eq:weights` (2.2) and the notion of conservative mild solution of §1.1.

A function on `𝕋³ × ℝ³` is represented by a function on `ℝ³ × ℝ³` that is
periodic in position for the lattice `ℤ³` (`Periodic`). The collision
operator acts in velocity only, pointwise in position, so the whole-space
operators `gain`, `loss` and `attenuation` of the library apply unchanged
with the constant kernel `Kernel.constant` (pseudo-Maxwellian molecules).
Integrals over `𝕋³` are integrals over the unit cell `cell`.

* `lat k` embeds `k ∈ ℤ³` in `Vel`.
* `B`, `D`, `A` are the paper's B(V), D(V), A(V). They coincide with the
  whole-space `profile`, `width` at γ = 0.
* `datum d` is (1.2): `ε B(V) ∑ₖ exp(-A(V)|x+v-k|²)`, the lattice
  periodisation of the whole-space datum `BoltzmannBlowup.datum` at γ = 0.
* `H`, `P`, `W` are the transported weights of `eq:weights` (2.2) with δ = 1/6, and
  `K t = |1-t|^{-1/3}`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Torus

/-- The lattice `ℤ³`. -/
abbrev Lattice := Fin 3 → ℤ

/-- The lattice point `k ∈ ℤ³` as a vector of `ℝ³`. -/
def lat (k : Lattice) : Vel := WithLp.toLp 2 (fun i => (k i : ℝ))

/-- The pseudo-Maxwellian (constant) collision kernel. -/
abbrev κ : Kernel := Kernel.constant

/-- `B(V) = V⁻³ L(V)^{-9/10}`. -/
def B (v : Vel) : ℝ := profile κ v

/-- `D(V) = V^{2/3} L(V)^{1/24}`. -/
def D (v : Vel) : ℝ := width κ v

/-- `A(V) = 1 + D(V)²`. -/
def A (v : Vel) : ℝ := 1 + D v ^ 2

/-- The periodic initial datum (1.2). -/
def datum (d : ℝ) (x v : Vel) : ℝ :=
  ∑' k : Lattice, d * B v * Real.exp (-(A v * ‖x + v - lat k‖ ^ 2))

/-- Free transport of the periodic datum. -/
def free (d t : ℝ) (x v : Vel) : ℝ := datum d (x - t • v) v

/-- Periodicity in position for the lattice `ℤ³`, i.e. a function on `𝕋³ × ℝ³`. -/
def Periodic (f : Gas) : Prop := ∀ t x v (k : Lattice), f t (x + lat k) v = f t x v

/-- The unit cell `[0,1)³`, a fundamental domain of `𝕋³ = ℝ³/ℤ³`. -/
def cell : Set Vel := {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

/-- Phase-space measure on `𝕋³ × ℝ³`. -/
abbrev phase : Measure (Vel × Vel) := (volume.restrict cell).prod volume

/-- The signed time `τ = 1 - t` to the focus. -/
def τ (t : ℝ) : ℝ := 1 - t

/-- `K = |1-t|^{-1/3}` in `eq:weights` (2.2). -/
def K (t : ℝ) : ℝ := |1 - t| ^ (-(1 / 3 : ℝ))

/-- The exponent δ = 1/6 of the radial majorant. -/
def δ : ℝ := 1 / 6

/-- The lattice Gaussian weight `H` of `eq:weights` (2.2). -/
def H (t : ℝ) (x v : Vel) : ℝ :=
  B v * ∑' k : Lattice, Real.exp (-(D v ^ 2 * ‖x + τ t • v - lat k‖ ^ 2 / 4))

/-- The radial weight `P = V^{-3-δ}` of `eq:weights` (2.2). -/
def P (v : Vel) : ℝ := bracket v ^ (-(3 + δ))

/-- The transported weight `W = H + P` of `eq:weights` (2.2). -/
def W (t : ℝ) (x v : Vel) : ℝ := H t x v + P v

/-- The radial weight `P_* = V^{-13/3}` of §3. -/
def Pstar (v : Vel) : ℝ := bracket v ^ (-(13 / 3 : ℝ))

/-- The weight `W_* = H + P_*` of §3. -/
def Wstar (t : ℝ) (x v : Vel) : ℝ := H t x v + Pstar v

/-- The mass density `ρ_f(t,x)`. -/
abbrev ρ (f : Gas) (t : ℝ) (x : Vel) : ℝ := density f t x

/-- A test moment over `𝕋³ × ℝ³` is absolutely convergent and equals its
initial value. -/
def ConservesMoment (d : ℝ) (f : Gas) (t : ℝ) (φ : Vel → ℝ) : Prop :=
  Integrable (fun z : Vel × Vel => φ z.2 * f t z.1 z.2) phase ∧
    (∫ z, φ z.2 * f t z.1 z.2 ∂phase) = ∫ z, φ z.2 * datum d z.1 z.2 ∂phase

/-- Conservation of mass, momentum and kinetic energy on the torus. -/
def Conserved (d : ℝ) (f : Gas) (t : ℝ) : Prop :=
  ConservesMoment d f t (fun _ => 1) ∧
  (∀ i : Fin 3, ConservesMoment d f t (fun v => v i)) ∧
  ConservesMoment d f t (fun v => ‖v‖ ^ 2)

/-- The integrated equation on the free line with initial point `z`, with
the gain and the loss separately integrable in time. -/
structure MildLine (d T : ℝ) (f : Gas) (z : Vel × Vel) : Prop where
  /-- At almost every time the two velocity integrals exist. -/
  velocity : ∀ᵐ s ∂volume.restrict (Icc 0 T),
    Integrable (gainTerm κ (f s (z.1 + s • z.2)) (f s (z.1 + s • z.2)) z.2)
      collisionMeasure ∧
    Integrable (fun w : Vel => f s (z.1 + s • z.2) w)
  /-- Time integrability of the gain. -/
  gain_time : IntegrableOn (fun s => gain κ f f s (z.1 + s • z.2) z.2) (Icc 0 T)
  /-- Time integrability of the loss. -/
  loss_time : IntegrableOn (fun s => f s (z.1 + s • z.2) z.2 *
    loss κ f s (z.1 + s • z.2) z.2) (Icc 0 T)
  /-- The integrated equation up to each time of the slab. -/
  equation : ∀ t ∈ Icc 0 T, f t (z.1 + t • z.2) z.2 =
    datum d z.1 z.2 + ∫ s in Icc 0 t, collisionRhs κ f s (z.1 + s • z.2) z.2

/-- Non-negative conservative mild solutions of (1.1) on `[0,T] × 𝕋³ × ℝ³`
with datum (1.2). -/
structure ConservativeMildOn (d T : ℝ) (f : Gas) : Prop where
  /-- Joint measurability. -/
  borel : BorelGas f
  /-- Periodicity in position. -/
  periodic : Periodic f
  /-- Non-negativity on the slab. -/
  nonneg : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v
  /-- Conservation of mass, momentum and energy. -/
  conserved : ∀ t ∈ Icc 0 T, Conserved d f t
  /-- The mild equation on almost every free line. -/
  lines : ∀ᵐ z : Vel × Vel ∂volume.prod volume, MildLine d T f z

/-- The positive map `eq:map` (2.7) with the periodic datum. -/
abbrev positiveMap (d : ℝ) : Gas → Gas := BoltzmannBlowup.positiveMap κ (datum d)

end BoltzmannBlowup.Torus
