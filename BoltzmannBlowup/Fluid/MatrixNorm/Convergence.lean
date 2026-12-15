module

public import BoltzmannBlowup.Fluid.MatrixNorm.Ball

/-!
# Strong H¹ convergence for fields on balls

Theorem 1 (iv), `th:main`, is expressed in the solution predicates by
a limit for each partial derivative and the value separately. In both
the weak and smooth settings, `h1_limit` assembles the usual H¹ norm,
`h1_integral` displays every matrix entry and `h1_graph` gives
convergence in the local Hilbert space. These results apply to every
real radius, including the empty ball.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid

open Rough MatrixNorm
open Velocity (ballMeasure)

variable {T t : ℝ} {a : ℝ → Data} {v : Field}

/-- L² integrability of the local weak derivative graph at each physical
time, on every ball. -/
theorem Rough.Local.finiteH1 (h : Local T a) (ht : t ∈ Ico 0 T) (R : ℝ) :
    FiniteH1 (ballMeasure R) (a t) := by
  have hm := (h.2 (max R 1) (zero_lt_one.trans_le (le_max_right _ _))).1 t ht
  have he : ballMeasure R ≤ ballMeasure (max R 1) :=
    Measure.restrict_mono (Metric.ball_subset_ball (le_max_left _ _)) le_rfl
  exact ⟨hm.1.mono_measure he,fun i => (hm.2 i).mono_measure he⟩

/-- The usual local H¹ norm tends to zero for the weak representatives. -/
theorem Rough.Local.h1_limit (h : Local T a) (hT : 0 < T) (R : ℝ) :
    Tendsto (fun t => h1Norm (ballMeasure R) (a t)) (𝓝[<] T) (𝓝 0) := by
  by_cases hR : 0 < R
  · obtain ⟨_,hv,hd⟩ := h.2 R hR
    exact tendsto_h1Norm ((eventually_time hT).mono fun _ ht => h.finiteH1 ht R) hv hd
  · have he : ballMeasure R = 0 := by
      rw [ballMeasure, Metric.ball_eq_empty.mpr (le_of_not_gt hR), Measure.restrict_empty]
    simp [h1Norm,he]

/-- Strong local convergence with weak derivatives in the integral formula for H¹. -/
theorem Rough.Local.h1_integral (h : Local T a) (hT : 0 < T) (R : ℝ) :
    Tendsto (fun t => Real.sqrt (∫ x in Metric.ball (0:Vel) R,
      ‖(a t).1 x‖ ^ 2 + ∑ i, ∑ j, ((a t).2 i x j) ^ 2)) (𝓝[<] T) (𝓝 0) :=
  (h.h1_limit hT R).congr' ((eventually_time hT).mono fun _ ht =>
    (h.finiteH1 ht R).h1Norm_integral)

/-- The actual restricted weak derivative graphs converge in the norm
of H¹ on the ball. -/
theorem Rough.Local.h1_graph (h : Local T a) (hT : 0 < T) (R : ℝ) :
    ∃ g : ℝ → H1 R, Tendsto g (𝓝[<] T) (𝓝 0) ∧ ∀ t ∈ Ico 0 T,
      (g t).val.fst =ᵐ[ballMeasure R] (a t).1 ∧
      ∀ i, (g t).val.snd i =ᵐ[ballMeasure R] (a t).2 i := by
  classical
  let g : ℝ → H1 R := fun t => if ht : t ∈ Ico 0 T then
    ofWeakOn (a t) (h.finiteH1 ht R) (h.1 t ht) else 0
  refine ⟨g,tendsto_zero_iff_norm_tendsto_zero.mpr ((h.h1_limit hT R).congr' ?_),?_⟩
  · filter_upwards [eventually_time hT] with t ht
    rw [show g t = _ from dite_eq_left ht,norm_ofWeakOn]
  · intro t ht
    rw [show g t = _ from dite_eq_left ht]
    exact ⟨(h.finiteH1 ht R).value.coeFn_toLp,fun i => ((h.finiteH1 ht R).column i).coeFn_toLp⟩

/-- All four classical L² norms are finite on every ball. -/
theorem LocalH1.finiteH1 (h : LocalH1 T v) (ht : t ∈ Ico 0 T) (R : ℝ) :
    FiniteH1 (ballMeasure R) (classical (v t)) :=
  (local_classical h).finiteH1 ht R

/-- Classical local convergence in the H¹ norm of the whole field. -/
theorem LocalH1.h1_limit (h : LocalH1 T v) (hT : 0 < T) (R : ℝ) :
    Tendsto (fun t => h1Norm (ballMeasure R) (classical (v t))) (𝓝[<] T) (𝓝 0) :=
  (local_classical h).h1_limit hT R

/-- The local H¹ integral explicitly using the classical partial derivatives. -/
theorem LocalH1.h1_integral (h : LocalH1 T v) (hT : 0 < T) (R : ℝ) :
    Tendsto (fun t => Real.sqrt (∫ x in Metric.ball (0:Vel) R,
      ‖v t x‖ ^ 2 + ∑ i, ∑ j, (spatialDerivative i (v t) x j) ^ 2)) (𝓝[<] T) (𝓝 0) :=
  (local_classical h).h1_integral hT R

/-- The classes of the smooth representatives tend to zero in H¹
on each ball with the Hilbert norm. -/
theorem LocalH1.h1_graph (h : LocalH1 T v) (hT : 0 < T) (R : ℝ) :
    ∃ g : ℝ → H1 R, Tendsto g (𝓝[<] T) (𝓝 0) ∧ ∀ t ∈ Ico 0 T,
      (g t).val.fst =ᵐ[ballMeasure R] v t ∧
      ∀ i, (g t).val.snd i =ᵐ[ballMeasure R] spatialDerivative i (v t) :=
  (local_classical h).h1_graph hT R

end BoltzmannBlowup.Fluid
