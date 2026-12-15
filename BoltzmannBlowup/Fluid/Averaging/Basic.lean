module

public import BoltzmannBlowup.Fluid.Mild.Transport

/-!
# Uniform short-flight control and velocity averages

For global continuation in Remark 4 of `sec:conclude`, we use compactness
of the velocity averages of bounded normalizations. A flight of spatial
parameter s advances time by εs. The forward direction lets us use the
estimate all the way to time zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Averaging

/-- Space-time points, ordered as time and position. -/
abbrev ST := ℝ × Vel

/-- Lebesgue measure on the closed ball of radius R. -/
abbrev BV (R : ℝ) : Measure Vel := volume.restrict (Metric.closedBall (0 : Vel) R)

/-- Product measure on a compact space-time box. -/
abbrev box (U R : ℝ) : Measure ST := (volume.restrict (Icc 0 U)).prod (BV R)

/-- Product measure with a compact velocity range. -/
abbrev phaseBox (U R : ℝ) : Measure (ST × Vel) := (box U R).prod (BV R)

/-- A velocity average at a space-time point. -/
def average (ψ : Vel → ℝ) (F : Gas) (z : ST) : ℝ := ∫ v, ψ v * F z.1 z.2 v

/-- Difference over a free flight whose spatial parameter is s. -/
def change (e s : ℝ) (F : Gas) (p : ST × Vel) : ℝ :=
  F (p.1.1 + e * s) (p.1.2 + s • p.2) p.2 - F p.1.1 p.1.2 p.2

/-- Bounded normalizations with uniform local L¹ control along short flights. -/
structure FlightFamily (e : ℕ → ℝ) (F : ℕ → Gas) : Prop where
  /-- A common upper bound on the scaling parameters. -/
  scale : ∃ E > (0 : ℝ), ∀ n, e n ∈ Icc 0 E
  /-- Space-time continuity on the nonnegative time axis. -/
  joint : ∀ n, Mild.Joint (Ici 0) (F n)
  /-- A common bound on each space-time-velocity box. -/
  bounded : ∀ U R : ℝ, 0 < U → 0 < R → ∃ B > (0 : ℝ), ∀ n, ∀ t ∈ Icc 0 U,
    ∀ x v, ‖x‖ ≤ R → ‖v‖ ≤ R → |F n t x v| ≤ B
  /-- Short flights produce uniformly small local integral changes. -/
  short : ∀ U R δ : ℝ, 0 < U → 0 < R → 0 < δ → ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∀ n,
    (∫ p, |change (e n) s (F n) p| ∂phaseBox U R) ≤ δ

variable {ε U R : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {ψ : Vel → ℝ}

/-- For a fixed positive ε one may formulate the transport estimate in elapsed time. -/
theorem FlightFamily.of_fixed (hε : 0 < ε) (hc : ∀ n, Mild.Joint (Ici 0) (F n))
    (hb : ∀ U R : ℝ, 0 < U → 0 < R → ∃ B > (0 : ℝ), ∀ n, ∀ t ∈ Icc 0 U, ∀ x v,
      ‖x‖ ≤ R → ‖v‖ ≤ R → |F n t x v| ≤ B)
    (hs : ∀ U R δ : ℝ, 0 < U → 0 < R → 0 < δ → ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∀ n,
      (∫ p : ST × Vel, |F n (p.1.1 + s) (freeX ε s p.1.2 p.2) p.2 - F n p.1.1 p.1.2 p.2|
        ∂phaseBox U R) ≤ δ) : FlightFamily (fun _ => ε) F := by
  refine ⟨⟨ε, hε, fun _ => ⟨hε.le, le_rfl⟩⟩, hc, hb, ?_⟩
  intro U R δ hU hR hδ
  have ht : Tendsto (fun s => ε * s) (𝓝[≥] (0 : ℝ)) (𝓝[≥] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ici (0:ℝ)) (a := 0))).const_mul ε
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_nonneg hε.le hs
  filter_upwards [ht.eventually (hs U R δ hU hR hδ)] with s h n
  simpa only [change, freeX, mul_div_cancel_left₀ s hε.ne'] using h n

/-- The closed set underlying a space-time box. -/
def region (U R : ℝ) : Set ST := Icc 0 U ×ˢ Metric.closedBall (0 : Vel) R

/-- Characterization by inequalities in the two coordinates. -/
theorem mem_region {z : ST} : z ∈ region U R ↔ z.1 ∈ Icc 0 U ∧ ‖z.2‖ ≤ R := by
  simp [region]

/-- Compactness of the testing region. -/
theorem region_compact (U R : ℝ) : IsCompact (region U R) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

/-- The product of the restricted measures equals the space-time restriction. -/
theorem box_eq (U R : ℝ) : box U R = volume.restrict (region U R) := by
  rw [region, Measure.volume_eq_prod, ← Measure.prod_restrict]

end BoltzmannBlowup.Fluid.Averaging
