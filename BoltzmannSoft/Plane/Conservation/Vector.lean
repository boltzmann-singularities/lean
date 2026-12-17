module

public import BoltzmannSoft.Plane.Conservation.Velocity
public import BoltzmannSoft.Plane.Data.Entropy
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Conservation of vector momentum

In the planar version of §2.2, finite mass and energy make the
momentum density Bochner integrable. Projecting this integral onto
the two coordinate axes recovers precisely the momentum identities
in `Conserved` for the solution of (1.1), `eq:be`.
This extends the argument to the dimension-two remark.

Main declarations `momentum_coordinates_iff`, `Conserved.vector_momentum` and
`IsMildFixedPoint.vector_momentum_global`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Plane

/-- The mass and kinetic energy bounds control the norm of the momentum
density, including for a signed phase slice. -/
theorem momentum_integrable_of_moments {g : Vel × Vel → ℝ}
    (hm : Integrable g (volume.prod volume))
    (he : Integrable (fun z : Vel × Vel => ‖z.2‖ ^ 2 * g z) (volume.prod volume)) :
    Integrable (fun z : Vel × Vel => g z • z.2) (volume.prod volume) := by
  have hv : AEStronglyMeasurable (fun z : Vel × Vel => z.2) (volume.prod volume) :=
    measurable_snd.aestronglyMeasurable
  refine (hm.norm.add he.norm).mono' (hm.aestronglyMeasurable.smul hv)
    (Eventually.of_forall fun z => ?_)
  change ‖g z • z.2‖ ≤ ‖g z‖ + ‖‖z.2‖ ^ 2 * g z‖
  rw [norm_smul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm ‖g z‖]
  have h : ‖z.2‖ ≤ 1 + ‖z.2‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖z.2‖ - 1 / 2)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg (g z))

/-- The vector momentum of (1.2) exists for every amplitude by scaling. -/
theorem datum_momentum_integrable (k : Kernel) (d : ℝ) :
    Integrable (fun z : Vel × Vel => datum k d z.1 z.2 • z.2) (volume.prod volume) := by
  obtain ⟨hm, he, -⟩ := initial_integrals k (d := 1) zero_lt_one
  have hi := momentum_integrable_of_moments hm he
  refine (hi.smul d).congr (Eventually.of_forall fun z => ?_)
  change d • (datum k 1 z.1 z.2 • z.2) = datum k d z.1 z.2 • z.2
  rw [smul_smul]
  simp only [datum, one_mul, mul_assoc]

private theorem momentum_coordinate {g : Vel × Vel → ℝ}
    (hi : Integrable (fun z : Vel × Vel => g z • z.2) (volume.prod volume)) (i : Fin 2) :
    Integrable (fun z : Vel × Vel => z.2 i * g z) (volume.prod volume) ∧
    (∫ z : Vel × Vel, g z • z.2 ∂volume.prod volume) i =
      ∫ z : Vel × Vel, z.2 i * g z ∂volume.prod volume := by
  let P : Vel →L[ℝ] ℝ := EuclideanSpace.proj i
  have he : (fun z : Vel × Vel => P (g z • z.2)) = (fun z => z.2 i * g z) :=
    funext fun z => mul_comm (g z) (z.2 i)
  have hI := P.integrable_comp hi
  have hP := P.integral_comp_comm hi
  rw [he] at hI hP
  exact ⟨hI, hP.symm⟩

variable {k : Kernel} {d t : ℝ} {f : Gas}

/-- With finite mass and kinetic energy, conserving the two scalar
momenta is equivalent to conserving the vector integral. -/
theorem momentum_coordinates_iff
    (hm : Integrable (fun z : Vel × Vel => f t z.1 z.2) (volume.prod volume))
    (he : Integrable (fun z : Vel × Vel => ‖z.2‖ ^ 2 * f t z.1 z.2) (volume.prod volume)) :
    (∀ i : Fin 2, ConservesMoment k d f t (fun v => v i)) ↔
      Integrable (fun z : Vel × Vel => f t z.1 z.2 • z.2) (volume.prod volume) ∧
      (∫ z : Vel × Vel, f t z.1 z.2 • z.2 ∂volume.prod volume) =
        ∫ z : Vel × Vel, datum k d z.1 z.2 • z.2 ∂volume.prod volume := by
  have hi := momentum_integrable_of_moments hm he
  have hi₀ := datum_momentum_integrable k d
  constructor
  · intro h
    refine ⟨hi, PiLp.ext fun i => ?_⟩
    exact (momentum_coordinate hi i).2.trans
      ((h i).2.trans (momentum_coordinate hi₀ i).2.symm)
  · rintro ⟨hj, h⟩ i
    obtain ⟨hc, hp⟩ := momentum_coordinate hj i
    exact ⟨hc, hp.symm.trans ((congrArg (fun v : Vel => v i) h).trans
      (momentum_coordinate hi₀ i).2)⟩

/-- The conservation laws at one time give the vector momentum identity. -/
theorem Conserved.vector_momentum (h : Conserved k d f t) :
    Integrable (fun z : Vel × Vel => f t z.1 z.2 • z.2) (volume.prod volume) ∧
    (∫ z : Vel × Vel, f t z.1 z.2 • z.2 ∂volume.prod volume) =
      ∫ z : Vel × Vel, datum k d z.1 z.2 • z.2 ∂volume.prod volume := by
  have hm : Integrable (fun z : Vel × Vel => f t z.1 z.2) (volume.prod volume) := by
    simpa only [one_mul] using h.1.1
  exact (momentum_coordinates_iff (k := k) (d := d) (f := f) (t := t) hm h.2.2.1).mp h.2.1

/-- The solution of (2.4) conserves vector momentum at every time in the interval. -/
theorem IsMildFixedPoint.vector_momentum_global (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : 0 ≤ t) (hT : inTime k t) :
    Integrable (fun z : Vel × Vel => f t z.1 z.2 • z.2) (volume.prod volume) ∧
    (∫ z : Vel × Vel, f t z.1 z.2 • z.2 ∂volume.prod volume) =
      ∫ z : Vel × Vel, datum k d z.1 z.2 • z.2 ∂volume.prod volume :=
  (hf.conserved_global hd hs ht hT).vector_momentum

/-- The solution of (2.4) conserves vector momentum through time two. -/
theorem IsMildFixedPoint.vector_momentum (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : t ∈ Icc (0 : ℝ) 2) :
    Integrable (fun z : Vel × Vel => f t z.1 z.2 • z.2) (volume.prod volume) ∧
    (∫ z : Vel × Vel, f t z.1 z.2 • z.2 ∂volume.prod volume) =
      ∫ z : Vel × Vel, datum k d z.1 z.2 • z.2 ∂volume.prod volume :=
  hf.vector_momentum_global hd hs ht.1 ((inTime_two k).mono ht.2)

end BoltzmannSoft.Plane
