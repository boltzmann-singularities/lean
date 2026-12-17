module

public import BoltzmannSoft.Plane.Conservation.Velocity
public import BoltzmannSoft.Plane.Data.Entropy

/-!
# Conservation, second moments and entropy of the solution

We extend §2.2 to the planar solution. The conserved
quantity `P_t` controls the spatial second moment at every
time in the interval. A quadratic moment and the pointwise bound
(2.5), `eq:approx`, then yield absolute integrability of the entropy.
This extends the argument to the dimension-two remark.

Main declarations `momentWeight_controls_position`, `IsMildFixedPoint.second_moments` and
`IsMildFixedPoint.integrals_global`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Plane

variable {k : Kernel} {d t : ℝ} {f : Gas}

/-- Moving second moment with the full spatial displacement. -/
theorem IsMildFixedPoint.moving_moment (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : 0 ≤ t) (hT : inTime k t) :
    Integrable (fun z : Vel × Vel => momentWeight t z.1 z.2 * f t z.1 z.2)
      (volume.prod volume) ∧
    (∫ z : Vel × Vel, momentWeight t z.1 z.2 * f t z.1 z.2 ∂volume.prod volume) =
      ∫ z, weightedDatum k d z ∂volume.prod volume :=
  hf.conserve_invariant hd hs ht hT momentWeight_transport (C := 1)
    (fun _ _ => by rw [one_mul])

/-- The displacement moment controls the spatial moment with the factor
`2(1+t²)` of §2.2, even after adding the velocity weight on the left. -/
theorem momentWeight_controls_position (ht : 0 ≤ t) (x v : Vel) :
    bracket v ^ 2 + ‖x‖ ^ 2 ≤ 2 * (1 + t ^ 2) * momentWeight t x v := by
  have hx := norm_add_le (x - t • v) (t • v)
  rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg ht] at hx
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hx 2
  simp only [momentWeight, bracket_sq]
  nlinarith only [hsq, sq_nonneg (‖x - t • v‖ - t * ‖v‖), sq_nonneg ‖v‖,
    sq_nonneg t, sq_nonneg (t * ‖x - t • v‖)]

/-- Finiteness of the full phase-space second moment on each time slice. -/
theorem IsMildFixedPoint.second_moments (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : 0 ≤ t) (hT : inTime k t) :
    Integrable (fun z : Vel × Vel => (bracket z.2 ^ 2 + ‖z.1‖ ^ 2) * f t z.1 z.2)
      (volume.prod volume) := by
  have h := hf.1.1
  unfold BorelGas at h
  have hm : Measurable (fun z : Vel × Vel => f t z.1 z.2) :=
    h.comp (show Measurable (fun z : Vel × Vel => (t,z)) by fun_prop)
  refine ((hf.moving_moment hd hs ht hT).1.const_mul (2 * (1 + t ^ 2))).mono'
    (by unfold bracket; fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hf.1.nonneg _ _ _)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (momentWeight_controls_position ht _ _) (hf.1.nonneg _ _ _)

/-- Finite mass, kinetic energy, spatial second moment and absolute
entropy at every time, including the focusing time and the continuation. -/
theorem IsMildFixedPoint.integrals_global (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : 0 ≤ t) (hT : inTime k t) :
    let g := fun z : Vel × Vel => f t z.1 z.2
    Integrable g (volume.prod volume) ∧
      Integrable (fun z => ‖z.2‖ ^ 2 * g z) (volume.prod volume) ∧
      Integrable (fun z => ‖z.1‖ ^ 2 * g z) (volume.prod volume) ∧
      Integrable (fun z => g z * Real.log (g z)) (volume.prod volume) := by
  intro g
  have h := hf.1.1
  unfold BorelGas at h
  have hm : Measurable g := h.comp (show Measurable (fun z : Vel × Vel => (t,z)) by fun_prop)
  have hn (z : Vel × Vel) : 0 ≤ g z := hf.1.nonneg _ _ _
  have hu (z : Vel × Vel) : g z ≤ 2 * d := hf.1.le_radius _ _ _
  have hi := hf.second_moments hd hs ht hT
  obtain ⟨hmass, -, he⟩ := hf.conserved_global hd hs ht hT
  refine ⟨?_, he.1, hi.mono' (by fun_prop) (Eventually.of_forall fun z => ?_),
    entropy_integrable_of_moments hm hn hu hi⟩
  · simpa only [one_mul] using hmass.1
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hn z))]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (hn z)

/-- Finite moments and absolute entropy on the interval around the focus. -/
theorem IsMildFixedPoint.integrals (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : t ∈ Icc (0 : ℝ) 2) :
    let g := fun z : Vel × Vel => f t z.1 z.2
    Integrable g (volume.prod volume) ∧
      Integrable (fun z => ‖z.2‖ ^ 2 * g z) (volume.prod volume) ∧
      Integrable (fun z => ‖z.1‖ ^ 2 * g z) (volume.prod volume) ∧
      Integrable (fun z => g z * Real.log (g z)) (volume.prod volume) :=
  hf.integrals_global hd hs ht.1 ((inTime_two k).mono ht.2)

end BoltzmannSoft.Plane
