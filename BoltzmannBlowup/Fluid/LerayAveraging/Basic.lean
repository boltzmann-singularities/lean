module

public import BoltzmannBlowup.Fluid.Averaging.Transport
public import BoltzmannBlowup.Fluid.LerayEntropy.Basic

/-!
# Uniform transport control for square-root fluctuations

For the Leray limit in Remark 4 of `sec:conclude`, the fluctuations absorb
the square root of the Gaussian weight. The averaging estimate then
uses unweighted L² spaces, including in the velocity variable. At this
stage no uniform pointwise bound or positive lower bound on the
time scales is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy

/-- Uniform local L² continuity along forward flights of spatial length s. -/
def Short (e : ℕ → ℝ) (H : ℕ → Gas) : Prop :=
  ∀ U R δ : ℝ, 0 < U → 0 < R → 0 < δ → ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∀ n,
    (∫ p, change (e n) s (H n) p ^ 2 ∂phaseBox U R) ≤ δ

/-- Extension by zero outside the physical time interval. This avoids imposing
measurability of the gas at negative times. -/
def restrictTime (U : ℝ) (G : Gas) (p : ST × Vel) : ℝ :=
  ({q : ST × Vel | q.1.1 ∈ Icc 0 U}.indicator (field G)) p

/-- The hypotheses of the spatial velocity averaging estimate. -/
structure Family (e : ℕ → ℝ) (H : ℕ → Gas) : Prop where
  /-- The time scales may tend to zero. -/
  scale : ∃ E > (0 : ℝ), ∀ n, e n ∈ Icc 0 E
  /-- Global L² bounds on every bounded interval of time. -/
  energy : ∀ U > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n,
    SquareBound volume (restrictTime U (H n)) C
  /-- The local flight errors tend to zero in L² uniformly in the family. -/
  short : Short e H

/-- Space-time measure on a bounded time interval, without spatial restriction. -/
abbrev slab (U : ℝ) : Measure ST :=
  (volume.restrict (Icc 0 U)).prod volume

/-- A bounded time interval and spatial ball, with unrestricted velocities. -/
abbrev cylinder (U R : ℝ) : Measure (ST × Vel) := (box U R).prod volume

/-- The spatial translation difference of a space-time field. -/
def shift (y : Vel) (f : ST → ℝ) (z : ST) : ℝ :=
  f (z.1, z.2 + y) - f z

/-- The spatial translation difference of a density. -/
def shiftV (y : Vel) (G : Gas) (p : ST × Vel) : ℝ :=
  G p.1.1 (p.1.2 + y) p.2 - G p.1.1 p.1.2 p.2

/-- Uniform local spatial translation continuity of real velocity averages. -/
def Spatial (f : ℕ → ST → ℝ) : Prop :=
  ∀ U R δ : ℝ, 0 < U → 0 < R → 0 < δ → ∀ᶠ y in 𝓝 (0 : Vel), ∀ n,
    Integrable (fun z => shift y (f n) z ^ 2) (box U R) ∧
    (∫ z, shift y (f n) z ^ 2 ∂box U R) ≤ δ

/-- Uniform spatial translation continuity, local in space-time and global in velocity. -/
def SpatialV (H : ℕ → Gas) : Prop :=
  ∀ U R δ : ℝ, 0 < U → 0 < R → 0 < δ → ∀ᶠ y in 𝓝 (0 : Vel), ∀ n,
    Integrable (fun p => shiftV y (H n) p ^ 2) (cylinder U R) ∧
    (∫ p, shiftV y (H n) p ^ 2 ∂cylinder U R) ≤ δ

/-- Strong local convergence to zero, with all velocities retained. -/
def Vanishes (H : ℕ → Gas) : Prop :=
  ∀ U R δ : ℝ, 0 < U → 0 < R → 0 < δ → ∀ᶠ n in atTop,
    (∫ p, field (H n) p ^ 2 ∂cylinder U R) ≤ δ

end BoltzmannBlowup.Fluid.LerayAveraging
