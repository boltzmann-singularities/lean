module

public import Landau.Galerkin.Stability
public import Landau.Galerkin.Error

/-!
# Comparing different Fourier cutoffs

The equation of each projected solution can also be written as the
unprojected equation plus a Fourier remainder. In the equation for
the difference of two projected solutions the two sources cancel.
The estimates of §3.1 then bound the difference on a closed slab by
the size of the two remainders, independently of either cutoff.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Landau.Galerkin
open Linear (SpatiallySmooth)
open Bernstein (Index mixed_sub mixed_smooth)

variable {a b : ℝ} {Q K : Set Phase} {P P' : Projector Q}
  {V : Fin 3 → ℝ → Phase → Phase} {F G U W : ℝ → Phase → ℝ} {u v : Phase → ℝ}

/-- Squared triangle inequality in the spatial derivatives. -/
theorem energySq_sub_le (m : ℕ) (hQ : IsCompact Q) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    energySq Q m (u - v) ≤ 2 * (energySq Q m u + energySq Q m v) := by
  unfold energySq
  rw [← integral_add (energy_integrable m hQ hu) (energy_integrable m hQ hv),
    ← integral_const_mul]
  refine integral_mono (energy_integrable m hQ (hu.sub hv))
    (((energy_integrable m hQ hu).add (energy_integrable m hQ hv)).const_mul _) fun x => ?_
  change energy m (u - v) x ≤ 2 * (energy m u x + energy m v x)
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change mixed i.2 1 (fun y => u y - v y) x ^ 2 ≤ _
  rw [mixed_sub _ _ hu hv]
  linarith only [sq_nonneg (mixed i.2 1 u x + mixed i.2 1 v x)]

/-- Fourier remainder of the spatial right hand side, with sign chosen
so that the actual derivative is the unprojected expression plus the remainder. -/
def remainder (P : Projector Q) (V : Fin 3 → ℝ → Phase → Phase)
    (F U : ℝ → Phase → ℝ) (t : ℝ) : Phase → ℝ :=
  P.apply (rhs V F U t) - rhs V F U t

namespace Slab
variable (H : Slab a b K V F)
include H

/-- The remainder is smooth in space and continuous in time through
every order. It need not be compactly supported. -/
theorem remainder_smooth (hQ : IsCompact Q) (P : Projector Q) (hu : SpatiallySmooth a b U) :
    SpatiallySmooth a b (remainder P V F U) :=
  (P.spatiallySmooth_apply hQ (H.rhs_smooth hu)).sub (H.rhs_smooth hu)

/-- Stability for an unprojected inhomogeneous equation on a compact
box. The source is arbitrary and the columns vanish off K. -/
theorem unprojected_stability (hQ : IsCompact Q) (hK : K ⊆ Q) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G U : ℝ → Phase → ℝ} {M : ℝ},
      SpatiallySmooth a b G → SpatiallySmooth a b U → U a = 0 →
      (∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => U s x) (rhs V G U t x) (Icc a b) t) →
      0 ≤ M → (∀ t ∈ Icc a b, energySq Q m (G t) ≤ M) →
      ∀ t ∈ Icc a b, energySq Q m (U t) ≤ C * M := by
  obtain ⟨A, hA, ha⟩ := H.estimate hQ hK m
  have hB : 1 ≤ 2 * A + 1 := by linarith only [hA]
  refine ⟨_, Real.exp_pos ((2 * A + 1) * (b - a)), ?_⟩
  intro G U M hG hU h₀ he hM hF t ht
  refine gronwall hB hM (energySq_continuousOn m hQ hU) (by rw [h₀, energySq_zero]) ?_ ht
  intro r hr
  have hs : SpatiallySmooth a b (rhs V G U) := (H.op_smooth hU).add hG
  refine ⟨_, energySq_hasDerivAt m hQ hU hs he hr, ?_⟩
  have h := Ioo_subset_Icc_self hr
  have hu := hU.smooth r h
  have hw := (H.op_smooth hU).smooth r h
  have hg := hG.smooth r h
  change 2 * (∫ x in Q, pairing m (U r) (op (fun l => V l r) (U r) + G r) x) ≤ _
  rw [pairing_add m hQ hu hw hg]
  linarith only [ha r h _ hu, pairing_le m hQ hu hg, hF _ h]

/-- The comparison is uniform over pairs of finite-dimensional spaces.
Nested spaces and a pre-existing exact solution are unnecessary. -/
theorem compare (hQ : IsCompact Q) (hK : K ⊆ Q) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P P' : Projector Q} {U W : ℝ → Phase → ℝ} {M : ℝ},
      GalerkinSolution P a b V F U → GalerkinSolution P' a b V F W → 0 ≤ M →
      (∀ t ∈ Icc a b, energySq Q m (remainder P V F U t) ≤ M) →
      (∀ t ∈ Icc a b, energySq Q m (remainder P' V F W t) ≤ M) →
      ∀ t ∈ Icc a b, energySq Q m (U t - W t) ≤ C * M := by
  obtain ⟨C, hC, hc⟩ := H.unprojected_stability hQ hK m
  refine ⟨4 * C, by positivity, ?_⟩
  intro P P' U W M hu hw hM hR hS t ht
  have hG := H.remainder_smooth hQ P hu.regular
  have hJ := H.remainder_smooth hQ P' hw.regular
  have h := hc (M := 4 * M) (hG.sub hJ) (hu.regular.sub hw.regular)
    (by simp only [hu.initial, hw.initial, sub_self]
        rfl)
  rw [show 4 * C * M = C * (4 * M) by ring]
  refine h ?_ (by positivity) ?_ t ht
  · intro r hr x
    refine ((hu.equation r hr x).sub (hw.equation r hr x)).congr_deriv ?_
    have hop : op (fun l => V l r) (fun y => U r y - W r y) x =
        op (fun l => V l r) (U r) x - op (fun l => V l r) (W r) x :=
      op_sub _ (hu.regular.smooth r hr) (hw.regular.smooth r hr) _
    simp only [rhs, Pi.sub_apply, remainder, hop]
    ring
  · intro r hr
    refine (energySq_sub_le m hQ (hG.smooth r hr) (hJ.smooth r hr)).trans ?_
    linarith only [hR r hr, hS r hr]

end Slab
end Landau.Galerkin
