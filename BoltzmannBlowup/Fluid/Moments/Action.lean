module

public import BoltzmannBlowup.Fluid.Moments.Gronwall
public import BoltzmannBlowup.Fluid.Mild.Factor

/-!
# Spatial differences of the attenuation factor

The mass estimate for spatial differences gives a Lipschitz bound
for the optical depth in `eq:split`. The exponential on a half-line
is Lipschitz with a constant given by its value at the upper endpoint.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {ε T U B c D L t r : ℝ} {F : Gas}

/-- Integrating the increment estimate in velocity controls the action
on every flight, uniformly up to the focus. -/
theorem Control.action_bound (h : Control ε T U B c D F) (hTU : T ≤ U)
    (hL : 0 ≤ L) (hm : IncrementMass T L F) (i : Fin 3)
    (hr : 0 < r) (ht : t ∈ Ico 0 T) (x v : Vel) :
    |increment i r (Mild.action ε F) t x v| ≤ r * (L * ∫ s in Icc 0 U, timeWeight T s) := by
  have htu := ht.2.le.trans hTU
  obtain ⟨C,hC⟩ := Mild.kernel_bounds h.knudsen h.focus h.slab
  have hi (x : Vel) : IntegrableOn (fun s => rho F s (freeX ε (s - t) x v)) (Icc 0 t) := by
    have hs := hC.density_source h.knudsen h.radius h.toSolution.weighted
    have hh := (hs.integrable ε (freeX ε (-t) x v) v).mono_set (Icc_subset_Icc le_rfl htu)
    simpa only [Mild.freeX_add, sub_eq_add_neg] using hh
  have hd : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ‖rho F s (freeX ε (s - t) (x + r • axis i) v) - rho F s (freeX ε (s - t) x v)‖ ≤
      r * L * timeWeight T s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have ht' : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hu : s ∈ Mild.regularTimes T U := ⟨⟨hs.1, hs.2.trans htu⟩,ht'.2.ne⟩
    have hf (y : Vel) := (weighted_mass hC h.radius h.toSolution.weighted hu y).int le_rfl
    let y := freeX ε (s-t) x v
    have he : freeX ε (s - t) (x + r • axis i) v = y + r • axis i :=
      add_right_comm _ _ _
    rw [Real.norm_eq_abs, he, rho, rho, mass, mass, ← integral_sub (hf _) (hf _)]
    exact (hm i r hr s ht' y).mass_le le_rfl
  rw [increment,Mild.action,Mild.action,← integral_sub (hi _) (hi _)]
  refine (norm_integral_le_of_norm_le
    ((Gain.integrableOn_timeWeight T 0 t).const_mul (r*L)) hd).trans ?_
  rw [integral_const_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (Gain.integrableOn_timeWeight T 0 U)
      (ae_of_all _ (Gain.timeWeight_nonneg T)) (ae_of_all _ (Icc_subset_Icc le_rfl htu)))
    (mul_nonneg hr.le hL)

/-- Lipschitz bound for the exponential below a fixed threshold. -/
theorem exp_lipschitz {a b d : ℝ} (ha : a ≤ d) (hb : b ≤ d) :
    |Real.exp a - Real.exp b| ≤ Real.exp d * |a-b| := by
  have aux (x y : ℝ) (hx : x ≤ d) :
      Real.exp x - Real.exp y ≤ Real.exp d * |x-y| := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, add_sub_cancel] at h
    have h' := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (Real.exp_pos x).le
    have h'' := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (abs_nonneg (x-y))
    linarith only [h,h',h'']
  rw [abs_le]
  refine ⟨?_, aux a b ha⟩
  rw [neg_le, neg_sub, abs_sub_comm]
  exact aux b a hb

/-- The multiplying exponential in the compensated, attenuated packet. -/
def attenuation (ε T : ℝ) (F : Gas) : Gas := fun t x v =>
  Real.exp (T / ε ^ 2 - (ε ^ 2)⁻¹ * Mild.action ε F t x v)

namespace Control

/-- The attenuation is at most the initial compensation. -/
theorem attenuation_le (h : Control ε T U B c D F) (ht : t ∈ Icc 0 U) (x v : Vel) :
    |attenuation ε T F t x v| ≤ Real.exp (T / ε ^ 2) := by
  rw [attenuation, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact sub_le_self _ (mul_nonneg (by positivity)
    (Mild.action_nonneg (fun _ hs _ _ => (h.positive hs _ _).le) ht _ _ _))

/-- The growing time coefficient in the derivative bound has finite
integral, giving a constant independent of the observation time. -/
theorem attenuation_bound (h : Control ε T U B c D F) (hTU : T ≤ U)
    (hL : 0 ≤ L) (hm : IncrementMass T L F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i r, 0 < r → ∀ t ∈ Ico 0 T, ∀ x v,
      |increment i r (attenuation ε T F) t x v| ≤ r * K := by
  let Q := ∫ s in Icc 0 U, timeWeight T s
  have hq : 0 ≤ Q := integral_nonneg (Gain.timeWeight_nonneg T)
  refine ⟨Real.exp (T / ε ^ 2) * (ε ^ 2)⁻¹ * (L*Q), by positivity,
    fun i r hr t ht x v => ?_⟩
  have ht' : t ∈ Icc 0 U := ⟨ht.1,ht.2.le.trans hTU⟩
  have ha (z : Vel) :
      T / ε ^ 2 - (ε ^ 2)⁻¹ * Mild.action ε F t z v ≤ T / ε ^ 2 :=
    sub_le_self _ (mul_nonneg (by positivity)
      (Mild.action_nonneg (fun _ hs _ _ => (h.positive hs _ _).le) ht' _ _ _))
  refine (exp_lipschitz (ha (x+r • axis i)) (ha x)).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε))]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.action_bound hTU hL hm i hr ht x v) (by positivity))
    (Real.exp_pos _).le).trans_eq (by unfold Q; ring)

end Control

end BoltzmannBlowup.Fluid.Moments
