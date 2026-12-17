module

public import Landau.Galerkin.Project
public import Landau.Galerkin.Projection
public import Landau.Linear.Mixed
public import Landau.Linear.Operator
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation of the Galerkin energy

For the projected equation in §3.1, each spatial word may be taken
through the time derivative. The energy is continuous up to both
endpoints. Its interior derivative is a Sobolev pairing with the full
right hand side, because that pairing removes the projection.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Landau.Galerkin
open Linear (SpatiallySmooth)
open Bernstein (Index mixed_smooth mixed_add mixed_sub)

variable {a b t : ℝ} {Q K : Set Phase} {P : Projector Q}
  {V : Fin 3 → ℝ → Phase → Phase} {F U W : ℝ → Phase → ℝ} {u v : Phase → ℝ}

/-- Sobolev pairing before spatial integration. -/
def pairing (m : ℕ) (u v : Phase → ℝ) (x : Phase) : ℝ :=
  ∑ i : Index m, mixed i.2 1 u x * mixed i.2 1 v x

/-- Continuity of mixed directional derivatives on a compact box. -/
theorem word_continuousOn {n : ℕ} (I : Word n) (hU : SpatiallySmooth a b U) :
    ContinuousOn (fun z : ℝ × Phase => mixed I 1 (U z.1) z.2) (Icc a b ×ˢ Q) :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Phase) ℝ (dir 1 ∘ I)).continuous
    |>.comp_continuousOn (hU.joint n)).mono (prod_mono_right (subset_univ _))

/-- The same energy on every time slice. -/
theorem energy_continuousOn (m : ℕ) (hU : SpatiallySmooth a b U) :
    ContinuousOn (fun z : ℝ × Phase => energy m (U z.1) z.2) (Icc a b ×ˢ Q) :=
  continuousOn_finsetSum _ fun i _ => (word_continuousOn i.2 hU).pow 2

/-- Joint continuity of the pointwise pairing. -/
theorem pairing_continuousOn (m : ℕ) (hU : SpatiallySmooth a b U) (hW : SpatiallySmooth a b W) :
    ContinuousOn (fun z : ℝ × Phase => pairing m (U z.1) (W z.1) z.2) (Icc a b ×ˢ Q) :=
  continuousOn_finsetSum _ fun i _ =>
    (word_continuousOn i.2 hU).mul (word_continuousOn i.2 hW)

/-- Continuity of the integrated energy up to both time endpoints. -/
theorem energySq_continuousOn (m : ℕ) (hQ : IsCompact Q) (hU : SpatiallySmooth a b U) :
    ContinuousOn (fun t => energySq Q m (U t)) (Icc a b) :=
  continuousOn_integral (U := fun t => energy m (U t)) hQ (energy_continuousOn m hU)

/-- The energy is nonnegative. -/
theorem energy_nonneg (m : ℕ) (u : Phase → ℝ) (x : Phase) : 0 ≤ energy m u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Nonnegativity of the integrated norm. -/
theorem energySq_nonneg (Q : Set Phase) (m : ℕ) (u : Phase → ℝ) : 0 ≤ energySq Q m u :=
  integral_nonneg (energy_nonneg m u)

/-- Integrability on any compact box for the energy of a smooth function. -/
theorem energy_integrable (m : ℕ) (hQ : IsCompact Q) (hu : ContDiff ℝ ∞ u) :
    IntegrableOn (energy m u) Q :=
  (show Continuous (energy m u) from continuous_finsetSum _ fun i _ =>
    (mixed_smooth i.2 1 hu).continuous.pow 2).continuousOn.integrableOn_compact hQ

/-- Integrability on any compact box for the two-function pairing. -/
theorem pairing_integrable (m : ℕ) (hQ : IsCompact Q) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) : IntegrableOn (pairing m u v) Q :=
  (show Continuous (pairing m u v) from continuous_finsetSum _ fun i _ =>
    (mixed_smooth i.2 1 hu).continuous.mul
      (mixed_smooth i.2 1 hv).continuous).continuousOn.integrableOn_compact hQ

/-- Differentiation of a compact-box integral by a uniform bound
on the derivative over the slab. -/
theorem integral_hasDerivAt (hQ : IsCompact Q)
    (hU : ContinuousOn (fun z : ℝ × Phase => U z.1 z.2) (Icc a b ×ˢ Q))
    (hW : ContinuousOn (fun z : ℝ × Phase => W z.1 z.2) (Icc a b ×ˢ Q))
    (he : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => U s x) (W t x) (Icc a b) t)
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => ∫ x in Q, U r x) (∫ x in Q, W t x) t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hQ).exists_bound_of_continuousOn hW
  have hi (r : ℝ) (hr : r ∈ Ioo a b) : IntegrableOn (U r) Q :=
    (hU.comp (f := fun x => (r, x)) (by fun_prop) (fun x hx => ⟨Ioo_subset_Icc_self hr, hx⟩))
      |>.integrableOn_compact hQ
  have hw : IntegrableOn (W t) Q :=
    (hW.comp (f := fun x => (t, x)) (by fun_prop) (fun x hx => ⟨Ioo_subset_Icc_self ht, hx⟩))
      |>.integrableOn_compact hQ
  have hne := Ioo_mem_nhds ht.1 ht.2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => M) (F := U) (F' := W) hne ?_ (hi t ht)
    hw.aestronglyMeasurable ?_ (integrableOn_const hQ.measure_lt_top.ne) ?_).2
  · filter_upwards [hne] with r hr
    exact (hi r hr).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
    exact fun r hr => hM (r, x) ⟨Ioo_subset_Icc_self hr, hx⟩
  · exact .of_forall fun x r hr =>
      (he r (Ioo_subset_Icc_self hr) x).hasDerivAt (Icc_mem_nhds hr.1 hr.2)

/-- The Sobolev energy derivative for an arbitrary smooth evolution. -/
theorem energySq_hasDerivAt (m : ℕ) (hQ : IsCompact Q)
    (hU : SpatiallySmooth a b U) (hW : SpatiallySmooth a b W)
    (he : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => U s x) (W t x) (Icc a b) t)
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => energySq Q m (U r)) (2 * ∫ x in Q, pairing m (U t) (W t) x) t := by
  rw [← integral_const_mul]
  refine integral_hasDerivAt (U := fun r => energy m (U r))
    (W := fun r x => 2 * pairing m (U r) (W r) x) hQ (energy_continuousOn m hU)
    (continuousOn_const.mul (pairing_continuousOn m hU hW)) ?_ ht
  intro r hr x
  unfold energy pairing
  rw [Finset.mul_sum]
  refine HasDerivWithinAt.fun_sum (A := fun i : Index m => fun s => mixed i.2 1 (U s) x ^ 2)
    fun i _ => ?_
  have h : HasDerivWithinAt (fun s => mixed i.2 1 (U s) x) (mixed i.2 1 (W r) x)
      (Icc a b) r :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i.1.val => Phase) ℝ (dir 1 ∘ i.2))
      |>.hasFDerivAt.comp_hasDerivWithinAt r
        (hU.hasDerivWithinAt_iteratedFDeriv hW he i.1.val r hr x)
  simpa [mul_assoc] using h.fun_pow 2

/-- Compact support of each unprojected right hand side. -/
theorem Slab.support_rhs (H : Slab a b K V F) (ht : t ∈ Icc a b) (U : ℝ → Phase → ℝ) :
    tsupport (rhs V F U t) ⊆ K := by
  refine closure_minimal ?_ H.compact.isClosed
  intro x hx
  by_contra hout
  obtain ⟨hf, hv⟩ := H.outside t ht x hout
  exact hx (show rhs V F U t x = 0 by rw [rhs, op, Linear.diffusion_zero _ hv, hf, add_zero])

/-- Energy identity for the actual Galerkin approximation. -/
theorem GalerkinSolution.energy_deriv (h : GalerkinSolution P a b V F U)
    (H : Slab a b K V F) (hP : P.Spectral) (hQ : IsCompact Q)
    (hK : K ⊆ interior Q) (m : ℕ) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => energySq Q m (U r))
      (2 * ∫ x in Q, pairing m (U t) (rhs V F U t) x) t := by
  have hw := H.rhs_smooth h.regular
  have ht' := Ioo_subset_Icc_self ht
  have hu := h.regular.smooth t ht'
  have hv := hw.smooth t ht'
  have hi (w : Phase → ℝ) (hs : ContDiff ℝ ∞ w) (i : Index m) :
      IntegrableOn (fun x => mixed i.2 1 (U t) x * mixed i.2 1 w x) Q :=
    ((mixed_smooth _ _ hu).continuous.mul (mixed_smooth _ _ hs).continuous).continuousOn
      |>.integrableOn_compact hQ
  refine (energySq_hasDerivAt m hQ h.regular (P.spatiallySmooth_apply hQ hw)
    h.equation ht).congr_deriv ?_
  unfold pairing
  rw [integral_finsetSum _ (fun i _ => hi _ (P.smooth_apply _) i),
    integral_finsetSum _ (fun i _ => hi _ hv i)]
  exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ =>
    hP.pair_mixed hQ i.2 (h.modes t ht') hv ((H.support_rhs ht' _).trans hK))

end Landau.Galerkin
