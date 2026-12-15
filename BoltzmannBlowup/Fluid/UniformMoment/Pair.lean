module

public import BoltzmannBlowup.Fluid.UniformMoment.Continuous
public import BoltzmannBlowup.Fluid.Current.Slice

/-!
# Spatial differentiation of the signed source before the focus

Section 5 estimates the first derivative of the collision in the
proof of `eq:integrated`. On each spatial ball the phase estimates
give at least four powers of velocity decay on all spatial jets.
`pair_domination` supplies a local integrable majorant at every order
for both gain and loss, directly on the limiting gas.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T t : ℝ} {F : Gas}

/-- Four velocity powers are available on all spatial jets up to any
fixed order on each bounded spatial ball before the focus. -/
theorem local_decay (hε : 0 < ε) (h : Classical.Regularity ε T F)
    (ht : t ∈ Ico 0 T) (m : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ i ≤ m, ∀ x v : Vel, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ i (fun y => F t y v) x‖ ≤ C * (bracket v ^ 4)⁻¹ := by
  obtain ⟨A,hA,ha⟩ := Classical.local_weight hε ht.2 R
  obtain ⟨D,hD,hd⟩ := Classical.common_bound (m := m) (fun i _ => h.bound i t ht)
  have ht' : t ∈ Icc 0 t := ⟨ht.1,le_rfl⟩
  refine ⟨D * (1 + |R|) ^ m * A, fun i hi x v hx => ?_⟩
  obtain ⟨J,hJ,_,hj⟩ := hd i hi
  have hu : bracket x ^ i ≤ (1 + |R|) ^ m :=
    (pow_le_pow_left₀ (bracket_pos x).le
      ((Classical.bracket_le x).trans (add_le_add le_rfl (hx.trans (le_abs_self R)))) i).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg R)) hi)
  have hw : bracket v ^ (-(11:ℝ) / 2) ≤ (bracket v ^ 4)⁻¹ := by
    rw [← Real.rpow_ofNat, ← Real.rpow_neg (bracket_pos v).le]
    exact Real.rpow_le_rpow_of_exponent_le (bracket_one v) (by norm_num)
  have hD' := zero_le_one.trans hD
  refine ((Current.classical_slice h ht).spatial_le i x v).trans ((hj t ht' x v).trans ?_)
  rw [mul_assoc (D * _)]
  exact mul_le_mul (mul_le_mul hJ hu (pow_nonneg (bracket_pos x).le i) hD')
    ((ha t ht' x v hx).trans (mul_le_mul_of_nonneg_left hw hA))
      (Classical.weight_pos ..).le (by positivity)

/-- Differentiation under the incoming or outgoing pair integral, with
the spatial variable as parameter on the full, untruncated solution. -/
theorem pair_domination (hε : 0 < ε) (h : Classical.Regularity ε T F)
    (ht : t ∈ Ico 0 T) (d : Bool) (v : Vel) :
    Classical.Dominated collisionMeasure (fun p x => Classical.term d (F t x) v p) := by
  have hf := Current.classical_slice h ht
  have hs (p : CollisionSpace) : ContDiff ℝ ∞ (fun x => Classical.term d (F t x) v p) :=
    (hf.smooth _).mul (hf.smooth _)
  have hc (x : Vel) : Continuous (Classical.term d (F t x) v) :=
    Classical.continuous_term (hf.phase.continuous.comp
      (continuous_const.prodMk continuous_id)) d v
  refine ⟨ae_of_all _ hs, Classical.jet_measurable (ae_of_all _ hs)
    (fun x => (hc x).aestronglyMeasurable), fun m x => ?_⟩
  obtain ⟨C,hd⟩ := local_decay hε h ht m (‖x‖+1)
  refine ⟨{y : Vel | ‖y‖ < ‖x‖+1},
    continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds (lt_add_one _)),
    _, Classical.tail_integrable.const_mul (2^m * C^2), ae_of_all _ (fun p y hy => ?_)⟩
  have hu (w : Vel) (i : ℕ) (hi : i ≤ m) := hd i hi y w (le_of_lt hy)
  refine (Classical.product_bound' (hf.smooth (Classical.first d v p))
    (hf.smooth (Classical.second d v p)) m y (hu _) (hu _)).trans ?_
  rw [mul_mul_mul_comm C _ C, ← sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [pow_zero, inv_one, one_mul] using Classical.inverse_product d v p 0

/-- Spatial smoothness of the full collision source before the focus. -/
theorem collision_smooth (hε : 0 < ε) (h : Classical.Regularity ε T F)
    (ht : t ∈ Ico 0 T) (v : Vel) :
    ContDiff ℝ ∞ (fun x => Q (F t x) (F t x) v) := by
  simp_rw [Classical.collision]
  exact (pair_domination hε h ht true v).contDiff.sub
    (pair_domination hε h ht false v).contDiff

end BoltzmannBlowup.Fluid.UniformMoment
