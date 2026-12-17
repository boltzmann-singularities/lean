module

public import Landau.Galerkin.Difference
public import Landau.Galerkin.Tails

/-!
# Uniform bounds for the Galerkin time derivatives

In §3.1 the spatial estimate at order m+2 controls the whole
unprojected right hand side at order m. Orthogonal projection can
only decrease this norm. One extra spatial order controls the
difference between the projected equation and the exact equation,
uniformly through both ends of the time slab.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Landau.Galerkin
open Bernstein (Index mixed_smooth)

variable {a b : ℝ} {Q K : Set Phase} {P : Projector Q}
  {V : Fin 3 → ℝ → Phase → Phase} {F U : ℝ → Phase → ℝ} {u : Phase → ℝ}

/-- A finite sum of integrated coordinate derivatives gives the
Sobolev energy on any compact box. -/
theorem energySq_eq_sum (m : ℕ) (hQ : IsCompact Q) (hu : ContDiff ℝ ∞ u) :
    energySq Q m u = ∑ i : Index m, ∫ x in Q, mixed i.2 1 u x ^ 2 := by
  unfold energySq energy
  exact integral_finsetSum _ fun i _ =>
    ((mixed_smooth i.2 1 hu).continuous.pow 2).continuousOn.integrableOn_compact hQ

/-- Orthogonality holds in each of the spatial energies for smooth
interior data. -/
theorem Projector.Spectral.energy_pythagoras (hP : P.Spectral) (hQ : IsCompact Q)
    (m : ℕ) (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ interior Q) :
    energySq Q m (P.apply u) + energySq Q m (P.apply u - u) = energySq Q m u := by
  rw [hP.energy_error hQ m hu hs, energySq_eq_sum m hQ (P.smooth_apply u),
    energySq_eq_sum m hQ hu, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hP.commute i.2 u hu hs]
  exact hP.pythagoras hQ (mixed_smooth i.2 1 hu).continuous

/-- The Fourier projection preserves the energy upper bound at every
order whenever the unprojected input is supported in the interior. -/
theorem Projector.Spectral.energy_contraction (hP : P.Spectral) (hQ : IsCompact Q)
    (m : ℕ) (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ interior Q) :
    energySq Q m (P.apply u) ≤ energySq Q m u := by
  rw [← hP.energy_pythagoras hQ m hu hs]
  exact le_add_of_nonneg_right (energySq_nonneg _ _ _)

namespace Slab
variable (H : Slab a b K V F)
include H

/-- The unprojected right hand side has a uniform Sobolev bound over
the whole slab and all finite spectral approximations on the box. -/
theorem rhs_bound (hQ : IsCompact Q) (hK : K ⊆ interior Q) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Projector Q} {U : ℝ → Phase → ℝ},
      P.Spectral → GalerkinSolution P a b V F U →
      ∀ t ∈ Icc a b, energySq Q m (rhs V F U t) ≤ C := by
  obtain ⟨A,hA,ha⟩ := H.op_bound hQ m
  obtain ⟨B,hB,hb⟩ := H.uniform_energy hQ hK (m + 2)
  obtain ⟨M,hM,hm⟩ := bounded_energy hQ H.forcing m
  refine ⟨2 * (A * B + M), by positivity, ?_⟩
  intro P U hP hU t ht
  refine (energySq_add_le m hQ ((H.op_smooth hU.regular).smooth t ht)
    (H.forcing.smooth t ht)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    ((ha t ht _ (hU.regular.smooth t ht)).trans
      (mul_le_mul_of_nonneg_left (hb hP hU t ht) hA)) (hm t ht)) (by norm_num)

/-- The actual right hand side of the Galerkin equation, hence its time
derivative on the open slab, is uniformly bounded through every order. -/
theorem projected_rhs_bound (hQ : IsCompact Q) (hK : K ⊆ interior Q) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Projector Q} {U : ℝ → Phase → ℝ},
      P.Spectral → GalerkinSolution P a b V F U →
      ∀ t ∈ Icc a b, energySq Q m (P.apply (rhs V F U t)) ≤ C := by
  obtain ⟨C,hC,h⟩ := H.rhs_bound hQ hK m
  exact ⟨C,hC,fun hP hU t ht => (hP.energy_contraction hQ m
    ((H.rhs_smooth hU.regular).smooth t ht) ((H.support_rhs ht _).trans hK)).trans
      (h hP hU t ht)⟩

/-- The squared energy of the discrepancy in the unprojected equation
decays at least as the inverse square of the frequency radius. -/
theorem remainder_bound {c : Cube} (hK : K ⊆ interior c.region) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ {U : ℝ → Phase → ℝ},
      GalerkinSolution (c.fourier N) a b V F U →
      ∀ t ∈ Icc a b, energySq c.region m (remainder (c.fourier N) V F U t) ≤
        C / (N : ℝ) ^ 2 := by
  obtain ⟨A,hA,ha⟩ := H.rhs_bound c.compact hK (m + 1)
  obtain ⟨C,hC,hc⟩ := projection_tail c m
  refine ⟨C * A, by positivity, ?_⟩
  intro N hN U hU t ht
  have h := hc N hN _ ((H.rhs_smooth hU.regular).smooth t ht) ((H.support_rhs ht _).trans hK)
  refine (h.trans (mul_le_mul_of_nonneg_left (ha (c.fourier_spectral N) hU t ht)
    (by positivity))).trans_eq ?_
  ring

/-- For any choice of Galerkin solutions the residual energies in the
unprojected equation vanish uniformly in time at every spatial order. -/
theorem remainder_uniform {c : Cube} (hK : K ⊆ interior c.region)
    {U : ℕ → ℝ → Phase → ℝ} (hu : ∀ n, GalerkinSolution (c.fourier n) a b V F (U n))
    (m : ℕ) :
    TendstoUniformlyOn (fun n t => energySq c.region m (remainder (c.fourier n) V F (U n) t))
      (fun _ => 0) atTop (Icc a b) := by
  obtain ⟨M,_,hm⟩ := H.rhs_bound c.compact hK (m + 1)
  exact projection_tail_uniform c m (U := fun n => rhs V F (U n))
    (fun n => (H.rhs_smooth (hu n).regular).smooth)
    (fun _ _ ht => (H.support_rhs ht _).trans hK)
    (M := M) (fun n => hm (c.fourier_spectral n) (hu n))

end Slab
end Landau.Galerkin
