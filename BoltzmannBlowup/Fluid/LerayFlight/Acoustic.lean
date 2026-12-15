module

public import BoltzmannBlowup.Fluid.Pressure.Coordinates
public import BoltzmannBlowup.Fluid.LerayAveraging.Basic

/-!
# Static tests for a fast acoustic system

For Remark 4 (`sec:conclude`), both momentum and the kinetic pressure
satisfy approximate balances. Only static spatial tests enter the
hypotheses. Their time defects need only be bounded in L¹.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Energy LerayAveraging

/-- A scalar spatial test. -/
abbrev Potential := Vel → ℝ

/-- One spatial test per velocity component. -/
abbrev Probe := Fin 3 → Vel → ℝ

/-- Scalar unknown of the system. -/
abbrev Scalar := ℝ → Vel → ℝ

/-- Spatial pairing of pressure and velocity against a test pair. -/
def pairing (p : Scalar) (u : Field) (t : ℝ) (φ : Potential) (W : Probe) :=
  (∫ x, p t x * φ x) + ∑ i, ∫ x, u t x i * W i x

/-- Divergence of the vector component. -/
def divergence (W : Probe) : Potential := ∑ i, Pressure.D i (W i)

/-- The gradient multiplied by the squared sound speed. -/
def drive (φ : Potential) : Probe := fun i => (5/3:ℝ) • Pressure.D i φ

/-- Smooth, compactly supported scalar test. -/
def Good (φ : Potential) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- Static spatial balances with small boundary errors and bounded
time-integrated defects on each finite interval. -/
structure Acoustic (e : ℕ → ℝ) (p : ℕ → Scalar) (u : ℕ → Field) : Prop where
  /-- Positive time scales. -/
  positive : ∀ n, 0 < e n
  /-- Fast acoustic regime. -/
  small : Tendsto e atTop (𝓝 0)
  /-- Pressure measurable on the slab. -/
  pressure_meas : ∀ n U, 0 ≤ U → AEStronglyMeasurable (Function.uncurry (p n)) (slab U)
  /-- Velocity components measurable on the slab. -/
  velocity_meas : ∀ n i U, 0 ≤ U → AEStronglyMeasurable
    (fun z : ℝ × Vel => u n z.1 z.2 i) (slab U)
  /-- Global-in-space square bounds on each time slice. -/
  energy : ∃ C > (0:ℝ), ∀ n t, 0 ≤ t → SquareBound volume (p n t) C ∧
    ∀ i, SquareBound volume (fun x => u n t x i) C
  /-- Uniformity is only required for one static test at a time. -/
  static : ∀ U > (0:ℝ), ∀ φ W, Good φ → (∀ i, Good (W i)) →
    ∃ (δ : ℕ → ℝ) (E : ℕ → ℝ → ℝ) (C : ℝ), Tendsto δ atTop (𝓝 0) ∧
      (∀ n, 0 ≤ δ n) ∧ (∀ n r, 0 ≤ E n r) ∧
      (∀ n, Integrable (E n) (volume.restrict (Icc 0 U))) ∧
      (∀ n, (∫ r in Icc 0 U, E n r) ≤ C) ∧
      ∀ n, ∀ a ∈ Icc 0 U, ∀ b ∈ Icc 0 U, a ≤ b →
        |pairing (p n) (u n) b φ W - pairing (p n) (u n) a φ W -
          (e n)⁻¹ * ∫ r in Icc a b, pairing (p n) (u n) r (divergence W) (drive φ)| ≤
            δ n + ∫ r in Icc a b, E n r


end BoltzmannBlowup.Fluid.LerayFlight
