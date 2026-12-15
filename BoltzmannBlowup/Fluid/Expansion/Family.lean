module

public import BoltzmannBlowup.Fluid.Expansion.Separated

/-!
# Uniform regularity of a fluid jet family

The fields sampled in §2 (`sec:regular`, `eq:approx`) have the required
uniform spatial bounds when the cutoff is fixed and the amplitude
belongs to the unit interval in absolute value. The explicit dependence
on the cutoff radius is treated separately. Main declarations
`static_regular` and `sample_family`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open BoltzmannBlowup.Fluid.Regular

/-- Spatial coordinate derivatives preserve compact support. -/
theorem compact_coordinate {ψ : Vel → ℝ} (h : HasCompactSupport ψ) (l : List Idx) :
    HasCompactSupport (xDeriv l ψ) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    exact (ih.fderiv ℝ).comp_left (g := fun L : Vel →L[ℝ] ℝ => L (axis i)) rfl

/-- Spatial integrability and uniform bounds of a fixed compactly supported cutoff. -/
theorem cutoff_bounds {ψ : Vel → ℝ} (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (l : List Idx) : ∃ B : ℝ, 0 ≤ B ∧ (∀ x, |xDeriv l ψ x| ≤ B) ∧
      Energy.SquareBound volume (xDeriv l ψ) B := by
  have hf := (smooth_xDeriv h l).continuous
  have hk := compact_coordinate hc l
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuous hf
  have hsq : HasCompactSupport (fun x => (xDeriv l ψ x) ^ 2) := by
    simp only [sq]
    exact hk.mul_right
  have hi : Integrable (fun x => (xDeriv l ψ x) ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (f := fun x => (xDeriv l ψ x) ^ 2)
      (hf.pow 2) hsq
  have hq := Energy.SquareBound.of_int hf.measurable hi
  refine ⟨max B (∫ x, (xDeriv l ψ x) ^ 2), hq.nonneg.trans (le_max_right _ _),
    fun x => ?_, hq.widen (le_max_right _ _)⟩
  rw [← Real.norm_eq_abs]
  exact (hB _).trans (le_max_left _ _)

/-- A time-independent, smooth compactly supported spatial function has
all the spatial regularity of a fluid component. -/
theorem static_regular (S : ℝ) {ψ : Vel → ℝ} (h : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : HydroRegular S (fun _ => ψ) where
  smooth _ _ := h
  continuous l := ((smooth_xDeriv h l).continuous.comp continuous_snd).continuousOn
  bounds l := by
    obtain ⟨B, hB, hb, hq⟩ := cutoff_bounds h hc l
    exact ⟨B, hB, fun _ _ => ⟨hb, hq.int, hq.le⟩⟩

/-- Fluid jets evaluated at every point of a slab. -/
abbrev JetField := ℝ → Vel → Jet

/-- All entries of a jet family have uniform spatial coefficients. -/
structure JetFamily {ι : Type*} (S : ℝ) (J : ι → JetField) : Prop where
  /-- Velocity. -/
  u : ∀ i : Idx, Spatial S (fun a t x => (J a t x).u i)
  /-- Pressure. -/
  p : Spatial S (fun a t x => (J a t x).p)
  /-- Thermal fluctuation. -/
  theta : Spatial S (fun a t x => (J a t x).theta)
  /-- Velocity gradient. -/
  du : ∀ i j, Spatial S (fun a t x => (J a t x).du i j)
  /-- Velocity Hessian. -/
  ddu : ∀ i j k, Spatial S (fun a t x => (J a t x).ddu i j k)
  /-- Thermal gradient. -/
  dTheta : ∀ i, Spatial S (fun a t x => (J a t x).dTheta i)
  /-- Time derivative of the fluid velocity. -/
  uTime : ∀ i, Spatial S (fun a t x => (J a t x).uTime i)
  /-- Time derivative of the velocity gradient. -/
  duTime : ∀ i j, Spatial S (fun a t x => (J a t x).duTime i j)
  /-- Time derivative of the pressure. -/
  pTime : Spatial S (fun a t x => (J a t x).pTime)

/-- Range of amplitudes needed for all sufficiently small ε. -/
abbrev Amplitude := {a : ℝ // |a| ≤ 1}

/-- The sampled profiles have joint uniform bounds over all allowed amplitudes. -/
theorem sample_family {S : ℝ} {U : Field} {p : Scalar} {ψ : Vel → ℝ}
    (h : HydroSolution S U p) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    JetFamily S (fun a : Amplitude => sample S U p ψ a.val) := by
  have hu (i : Idx) := spatial_fluid (ι := Amplitude) (h.velocity i).toHydroRegular
  have ht (i : Idx) := spatial_fluid (ι := Amplitude) (h.velocity i).time
  have hp := spatial_fluid (ι := Amplitude) (static_regular S hψ hc)
  have ha (a : Amplitude) : |a.val| ≤ 1 := a.property
  exact {
    u := hu
    p := spatial_fluid h.pressure.toHydroRegular
    theta := hp.scale zero_le_one ha
    du := fun i j => (hu i).jet [j]
    ddu := fun i j k => (hu i).jet [k,j]
    dTheta := fun i => (hp.jet [i]).scale zero_le_one ha
    uTime := ht
    duTime := fun i j => (ht i).jet [j]
    pTime := spatial_fluid h.pressure.time
  }

end BoltzmannBlowup.Fluid.Expansion
