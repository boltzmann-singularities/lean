module

public import Landau.Galerkin.Commutator
public import Landau.Galerkin.Energy
public import Landau.Galerkin.Principal

/-!
# Uniform Sobolev energy estimates

Section 3.1 following (3.3). At each spatial order the commutator can be
absorbed by precisely the sum of squares in the principal part. The
remaining constants depend only on the columns, the box, the slab and
the order. The estimates hold for every spectral projection at once.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Landau.Galerkin
open Bernstein (Index mixed_add mixed_smooth)

variable {a b t : ℝ} {Q K : Set Phase} {P : Projector Q}
  {V : Fin 3 → ℝ → Phase → Phase} {F G U : ℝ → Phase → ℝ} {u v : Phase → ℝ}

/-- Cauchy–Schwarz in the spatial words, integrated over the box. -/
theorem pairing_le (m : ℕ) (hQ : IsCompact Q) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    2 * (∫ x in Q, pairing m u v x) ≤ energySq Q m u + energySq Q m v := by
  unfold energySq
  rw [← integral_const_mul, ← integral_add (energy_integrable m hQ hu) (energy_integrable m hQ hv)]
  refine integral_mono ((pairing_integrable m hQ hu hv).const_mul _)
    ((energy_integrable m hQ hu).add (energy_integrable m hQ hv)) (fun x => ?_)
  change 2 * pairing m u v x ≤ energy m u x + energy m v x
  unfold pairing energy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    linarith only [sq_nonneg (mixed i.2 1 u x - mixed i.2 1 v x)]

/-- The forcing term enters linearly in the energy identity. -/
theorem pairing_add (m : ℕ) (hQ : IsCompact Q) {w : Phase → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    (∫ x in Q, pairing m u (v + w) x) =
      (∫ x in Q, pairing m u v x) + ∫ x in Q, pairing m u w x := by
  rw [← integral_add (pairing_integrable m hQ hu hv) (pairing_integrable m hQ hu hw)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  unfold pairing
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← mixed_add i.2 1 hv hw]
  rfl

/-- Squared norm of the sum of two spatial functions. -/
theorem energySq_add_le (m : ℕ) (hQ : IsCompact Q) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    energySq Q m (u + v) ≤ 2 * (energySq Q m u + energySq Q m v) := by
  unfold energySq
  rw [← integral_add (energy_integrable m hQ hu) (energy_integrable m hQ hv),
    ← integral_const_mul]
  refine integral_mono (energy_integrable m hQ (hu.add hv))
    (((energy_integrable m hQ hu).add (energy_integrable m hQ hv)).const_mul _) fun x => ?_
  change energy m (u + v) x ≤ 2 * (energy m u x + energy m v x)
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change mixed i.2 1 (fun y => u y + v y) x ^ 2 ≤ _
  rw [mixed_add _ _ hu hv]
  linarith only [sq_nonneg (mixed i.2 1 u x - mixed i.2 1 v x)]

namespace Slab
variable (H : Slab a b K V F)
include H

/-- Operator bound from H^(m+2) to H^m, uniform throughout a slab. -/
theorem op_bound (hQ : IsCompact Q) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ u : Phase → ℝ, ContDiff ℝ ∞ u →
      energySq Q m (op (fun l => V l t) u) ≤ C * energySq Q (m+2) u := by
  obtain ⟨C, hC, hc⟩ := energy_op_le H.columns H.compact
    (fun l t ht x hx => (H.outside t ht x hx).2 l) m
  refine ⟨C, hC, fun t ht u hu => ?_⟩
  have hv (l) := (H.columns l).smooth t ht
  unfold energySq
  rw [← integral_const_mul]
  exact integral_mono (energy_integrable m hQ (Galerkin.op_smooth hv hu))
    ((energy_integrable (m+2) hQ hu).const_mul C) (hc t ht u hu)

/-- The good gradient squares absorb all first hits on the coefficients. -/
theorem estimate (hQ : IsCompact Q) (hK : K ⊆ Q) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ u : Phase → ℝ, ContDiff ℝ ∞ u →
      (∫ x in Q, pairing m u (op (fun l => V l t) u) x) ≤ C * energySq Q m u := by
  obtain ⟨A, hA, ha⟩ := H.exists_principal_le hQ hK
  obtain ⟨B, hB, hb⟩ := commutator_estimate H.columns H.compact
    (fun l t ht x hx => (H.outside t ht x hx).2 l) m
  refine ⟨A + B, add_nonneg hA hB, fun t ht u hu => ?_⟩
  let W := fun l => V l t
  have hw (l) : ContDiff ℝ ∞ (W l) := (H.columns l).smooth t ht
  let p := fun x => ∑ i : Index m, mixed i.2 1 u x * op W (mixed i.2 1 u) x
  have hp : IntegrableOn p Q :=
    (principal_continuous m hw hu).continuousOn.integrableOn_compact hQ
  have hd := (dissipation_continuous m hw hu).continuousOn.integrableOn_compact hQ
    (μ := volume)
  have he := (energy_integrable m hQ hu).const_mul B
  have hj := pairing_integrable m hQ hu (Galerkin.op_smooth hw hu)
  have hpt (x : Phase) : pairing m u (op W u) x - p x ≤
      dissipation m W u x + B * energy m u x := by
    simpa only [pairing, p, W, mul_sub, Finset.sum_sub_distrib] using hb t ht u hu x
  have hI : (∫ x in Q, pairing m u (op W u) x - p x) ≤
      ∫ x in Q, dissipation m W u x + B * energy m u x :=
    integral_mono (hj.sub hp) (hd.add he) hpt
  rw [integral_sub hj hp, integral_add hd he, integral_const_mul] at hI
  have hp' : (∫ x in Q, p x) ≤ -(∫ x in Q, dissipation m W u x) + A * energySq Q m u :=
    ha t ht m u hu
  change (∫ x in Q, pairing m u (op W u) x) ≤ _
  unfold energySq at hp' ⊢
  linarith only [hp', hI]

/-- Differential inequality from §3.1, retaining the dependence on the
forcing so it also applies to differences of approximate solutions. -/
theorem differential_inequality (hQ : IsCompact Q) (hK : K ⊆ interior Q) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {P : Projector Q} {G U : ℝ → Phase → ℝ},
      P.Spectral → Slab a b K V G → GalerkinSolution P a b V G U → ∀ t ∈ Ioo a b,
      ∃ d : ℝ, HasDerivAt (fun r => energySq Q m (U r)) d t ∧
        d ≤ B * energySq Q m (U t) + energySq Q m (G t) := by
  obtain ⟨C, hC, hc⟩ := H.estimate hQ (hK.trans interior_subset) m
  refine ⟨2 * C + 1, by linarith only [hC], ?_⟩
  intro P G U hP hG hU t ht
  refine ⟨_, hU.energy_deriv hG hP hQ hK m ht, ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have hu := hU.regular.smooth t ht'
  have hw := Galerkin.op_smooth (fun l => (H.columns l).smooth t ht') hu
  have hg := hG.forcing.smooth t ht'
  change 2 * (∫ x in Q, pairing m (U t) (op (fun l => V l t) (U t) + G t) x) ≤ _
  rw [pairing_add m hQ hu hw hg]
  linarith only [hc t ht' _ hu, pairing_le m hQ hu hg]

end Slab
end Landau.Galerkin
