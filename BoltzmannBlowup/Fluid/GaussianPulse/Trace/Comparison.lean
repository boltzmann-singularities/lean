module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Orders
public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Flight
public import BoltzmannBlowup.Fluid.Conclusion.Rate

/-!
# Velocity moments of a perturbed Gaussian pulse

For `eq:split` and `eq:control`, the attenuated free pulse supplies
a positive fraction of the central moment. Both the regular gas
and the broad remainder have a common integrable majorant at
every nonnegative real order strictly below 3/2.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {T m : ℝ} {H F : Gas}

/-- Pointwise comparisons of the full central moment with the free
one. The additive error is integrable uniformly in time. -/
structure Linked (T m : ℝ) (H F : Gas) : Prop where
  /-- The full weighted density is measurable in velocity. -/
  measurable : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (weighted m F t) volume
  /-- The gas stays nonnegative, including at the trace. -/
  nonneg : ∀ t ∈ Icc 0 T, ∀ v, 0 ≤ weighted m F t v
  /-- Ordinary pointwise continuity up to the focus. -/
  limit : ∀ v, Tendsto (fun t => weighted m F t v) (𝓝[<] T) (𝓝 (weighted m F T v))
  /-- A fixed positive fraction of the free pulse survives. -/
  retained : ∃ c > (0:ℝ), ∀ t ∈ Icc 0 T, ∀ v, c * weighted m H t v ≤ weighted m F t v
  /-- The regular gas and collision remainder have an integrable majorant. -/
  upper : ∃ A > (0:ℝ), ∃ g : Vel → ℝ, Integrable g ∧
    ∀ t ∈ Icc 0 T, ∀ v, weighted m F t v ≤ g v + A * weighted m H t v

open Mild Gain

variable {U : ℝ}

private theorem majorant (h : Comparison T H F) (hm : 0 ≤ m) (hm' : m < 3/2) :
    ∃ A > (0:ℝ), ∃ g : Vel → ℝ, Integrable g ∧ ∀ t ∈ Icc 0 T, ∀ v,
      weighted m F t v ≤ g v + A * weighted m H t v := by
  obtain ⟨A,hA,K,hK,hu⟩ := h.upper
  let g := fun v : Vel => K * bracket v ^ (-(9/2-m))
  refine ⟨A,hA,g,(integrable_bracket (show 3 < 9/2-m by linarith)).const_mul _,?_⟩
  intro t ht v
  rw [weighted,weighted]
  refine (mul_le_mul_of_nonneg_left (hu t ht v) (Real.rpow_nonneg (norm_nonneg _) m)).trans ?_
  rw [mul_add,mul_left_comm _ A]
  refine add_le_add_left ?_ _
  have hv := bracket_pos v
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (norm_nonneg _) (norm_le_bracket v) hm) (by positivity)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add hv,show m + -(9/2:ℝ) = -(9/2-m) by ring]

/-- Pointwise lower and upper comparisons imply weighted controls
when the gas is jointly continuous on the closed slab. -/
theorem Linked.of_joint (hT : 0 < T) (hU : T ≤ U)
    (hF : Joint (Icc 0 U) F) (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 ≤ F t x v)
    (lower : ∃ c > (0:ℝ), ∀ t ∈ Icc 0 T, ∀ v, c * H t 0 v ≤ F t 0 v)
    (upper : ∃ A > (0:ℝ), ∃ g : Vel → ℝ, Integrable g ∧
      ∀ t ∈ Icc 0 T, ∀ v, weighted m F t v ≤ g v + A * weighted m H t v) :
    Linked T m H F := by
  have htime := Icc_subset_Icc (le_refl (0:ℝ)) hU
  obtain ⟨c,hc,hl⟩ := lower
  refine ⟨?_,?_,?_,⟨c,hc,?_⟩,upper⟩
  · intro t ht
    have hw : Measurable (fun v : Vel => ‖v‖^m) := measurable_norm.pow_const m
    exact (hw.mul (hF.measurable (htime ht) 0)).aestronglyMeasurable
  · intro t ht v
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hp t (htime ht) 0 v)
  · intro v
    have hf : ContinuousOn (fun t => F t 0 v) (Icc 0 T) :=
      ContinuousOn.comp hF (f := fun t => (t,0,v)) (by fun_prop)
        (fun _ ht => ⟨htime ht,trivial⟩)
    refine Tendsto.const_mul _ ((hf T ⟨hT.le,le_rfl⟩).mono_left ?_)
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      ((eventually_before hT).mono fun _ ht => ⟨ht.1,ht.2.le⟩))
  · intro t ht v
    rw [weighted,weighted,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hl t ht v) (Real.rpow_nonneg (norm_nonneg _) _)

/-- The broad error in the nonlinear equation is uniformly integrable
with all nonnegative velocity weights strictly below order 3/2. -/
theorem Comparison.linked (h : Comparison T H F) (hT : 0 < T) (hU : T ≤ U)
    (hF : Joint (Icc 0 U) F) (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v)
    (hm : 0 ≤ m) (hm' : m < 3/2) : Linked T m H F :=
  Linked.of_joint hT hU hF (fun t ht x v => (hp t ht x v).le) h.lower (majorant h hm hm')

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
