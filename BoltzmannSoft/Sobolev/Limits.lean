module

public import BoltzmannSoft.Sobolev.Complex
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# The infinite upper limit in Theorem 1

Section 2.6. For `eq:sob` (1.4), arbitrarily large values in every left
neighbourhood of time one give an infinite upper limit in the extended
nonnegative reals. The same argument applies to real and complex cutoffs.

Main declarations `SpatialSobolevBreakdown.integrable` and
`SpatialSobolevBreakdown.limsup_eq_top`.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace BoltzmannSoft

private theorem limsup_eq_top_of_unbounded_left (u : ℝ → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧ M < u t) :
    limsup (fun t => ENNReal.ofReal (u t)) (𝓝[<] (1 : ℝ)) = ⊤ := by
  rw [← top_le_iff, ← forall_lt_iff_le]
  intro y hy
  obtain ⟨z, hyz, hz⟩ := exists_between hy
  refine hyz.trans_le (le_limsup_of_frequently_le' ?_)
  refine (nhdsLT_basis (1 : ℝ)).frequently_iff.mpr ?_
  intro a ha
  obtain ⟨t, ht, -, hu⟩ := h (1 - a) (sub_pos.mpr ha) z.toReal
  rw [sub_sub_cancel] at ht
  exact ⟨t, ht, ((ENNReal.lt_ofReal_iff_toReal_lt hz.ne).mpr hu).le⟩

/-- The infinite upper limit in (1.4) for a real-valued cutoff. -/
theorem MixedBlowup.limsup_eq_top {f : Gas} {s : ℝ} {χ : Vel × Vel → ℝ}
    (h : MixedBlowup f s χ) :
    limsup (fun t => ENNReal.ofReal (mixedNorm s (fun p => χ p * f t p.1 p.2)))
      (𝓝[<] (1 : ℝ)) = ⊤ :=
  limsup_eq_top_of_unbounded_left (fun t => mixedNorm s (fun p => χ p * f t p.1 p.2)) h.2

/-- The infinite upper limit in (1.4) for a complex-valued cutoff. -/
theorem ComplexMixedBlowup.limsup_eq_top {f : Gas} {s : ℝ} {χ : Vel × Vel → ℂ}
    (h : ComplexMixedBlowup f s χ) :
    limsup (fun t => ENNReal.ofReal
      (complexMixedNorm s (fun p => χ p * (f t p.1 p.2 : ℂ)))) (𝓝[<] (1 : ℝ)) = ⊤ :=
  limsup_eq_top_of_unbounded_left
    (fun t => complexMixedNorm s (fun p => χ p * (f t p.1 p.2 : ℂ))) h.2

/-- Equation (1.4) for every allowed cutoff and every order in the
stated range, in terms of the literal one-sided limsup. -/
theorem SpatialSobolevBreakdown.limsup_eq_top {k : Kernel} {f : Gas}
    (h : SpatialSobolevBreakdown k f) {χ : Vel × Vel → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hone : ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1)
    {s : ℝ} (hs : spatialIndex k + 3 / 2 < s) :
    limsup (fun t => ENNReal.ofReal
      (complexMixedNorm s (fun p => χ p * (f t p.1 p.2 : ℂ)))) (𝓝[<] (1 : ℝ)) = ⊤ :=
  (h χ hχ hc hone s hs).limsup_eq_top

/-- The norms in (1.4) are finite on the entire half-open interval
before the focus, including the initial time. -/
theorem SpatialSobolevBreakdown.integrable {k : Kernel} {f : Gas}
    (h : SpatialSobolevBreakdown k f) {χ : Vel × Vel → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hone : ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1)
    {s : ℝ} (hs : spatialIndex k + 3 / 2 < s) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Integrable (complexSpatialEnergy s (fun p => χ p * (f t p.1 p.2 : ℂ)))
      (volume.prod volume) :=
  (h χ hχ hc hone s hs).1 t ht

end BoltzmannSoft
