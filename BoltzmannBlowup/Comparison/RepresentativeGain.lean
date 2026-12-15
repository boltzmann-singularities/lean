module

public import BoltzmannBlowup.Comparison.RepresentativeFrequency
public import BoltzmannBlowup.Conservation.Balance
public import BoltzmannBlowup.Characteristics.GainEstimate

/-!
# The gain integral is finite on almost every line

For the comparison in Theorem 1 (§2.4, `theo:main`), the mass and
energy of a Borel representative suffice for absolute convergence of
the velocity and angle integral in the gain. We apply the collision
identity of §2.3 with the constant test function one before taking
any real integrals. The free shear then gives `gain_on_lines`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal

namespace BoltzmannBlowup.Comparison

variable {k : Kernel} {d T : ℝ} {f : Gas}

private theorem gain_pair_speed (k : Kernel) (v w : Vel) :
    ‖v - w‖ ^ k.γ ≤ 2 * bracket v ^ 2 * bracket w ^ 2 := by
  have h : 1 ≤ bracket (v - w) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have h' : bracket (v - w) ≤ bracket (v - w) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left (zero_le_one.trans h) h
  refine ((speed_le_bracket k (v - w)).trans h').trans ?_
  rw [bracket_sq, bracket_sq, bracket_sq]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v w) 2,
    sq_nonneg (‖v‖ - ‖w‖), mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]

private theorem gain_pair_finite (k : Kernel) {g : Vel → ℝ}
    (hm : Measurable g) (hn : ∀ v, 0 ≤ g v)
    (hi : Integrable (fun v => bracket v ^ 2 * g v)) :
    (∫⁻ v, ∫⁻ w, ENNReal.ofReal (‖v - w‖ ^ k.γ * (g v * g w))) < ∞ := by
  let D (z : Vel × Vel) := 2 * ((bracket z.1 ^ 2 * g z.1) * (bracket z.2 ^ 2 * g z.2))
  have hD : Measurable D := by unfold D bracket; fun_prop
  have hI : Integrable D (volume.prod volume) := (hi.mul_prod hi).const_mul 2
  have hp : 0 ≤ᵐ[(volume : Measure Vel).prod volume] D := ae_of_all _ fun z =>
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg _) (hn z.1))
      (mul_nonneg (sq_nonneg _) (hn z.2)))
  have h := (hasFiniteIntegral_iff_ofReal hp).mp hI.hasFiniteIntegral
  rw [lintegral_prod _ hD.ennreal_ofReal.aemeasurable] at h
  refine lt_of_le_of_lt (lintegral_mono fun v => lintegral_mono fun w => ?_) h
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (gain_pair_speed k v w)
    (mul_nonneg (hn v) (hn w))).trans_eq ?_
  unfold D
  ring

private theorem gain_velocity_ae (k : Kernel) {g : Vel → ℝ}
    (hm : Measurable g) (hn : ∀ v, 0 ≤ g v)
    (hi : Integrable (fun v => bracket v ^ 2 * g v)) :
    ∀ᵐ v : Vel, Integrable (gainTerm k g g v) collisionMeasure := by
  let G (z : Vel × CollisionSpace) := gainTerm k g g z.1 z.2
  have hG : Measurable G := by unfold G gainTerm postV postW; fun_prop
  have hp : 0 ≤ᵐ[(volume : Measure Vel).prod collisionMeasure] G := ae_of_all _ fun _ =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (hn _) (hn _))
  suffices h : Integrable G (volume.prod collisionMeasure) from h.prod_right_ae
  refine ⟨hG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
  rw [lintegral_prod _ hG.ennreal_ofReal.aemeasurable]
  let P := fun p : Vel × Vel => ENNReal.ofReal (‖p.1 - p.2‖ ^ k.γ * (g p.1 * g p.2))
  have hP : Measurable P :=
    ((show Measurable (fun p : Vel × Vel => ‖p.1 - p.2‖ ^ k.γ) by fun_prop).mul
      ((hm.comp measurable_fst).mul (hm.comp measurable_snd))).ennreal_ofReal
  have hs (v w : Vel) : P (w,v) = P (v,w) := by
    simp only [P, norm_sub_rev w v, mul_comm (g w) (g v)]
  have he := collision_invariant_lintegral (W := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ _ _ _ => rfl) hP hs
  simp only [ENNReal.ofReal_one, one_mul] at he
  refine lt_of_eq_of_lt ?_ (gain_pair_finite k hm hn hi)
  refine Eq.trans ?_ he
  refine lintegral_congr fun v => ?_
  have hv : Measurable (gainTerm k g g v) := by unfold gainTerm postV postW; fun_prop
  change (∫⁻ z, ENNReal.ofReal (gainTerm k g g v z) ∂(volume : Measure Vel).prod scattering) = _
  rw [lintegral_prod _ hv.ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun w => lintegral_congr fun σ => ?_
  have hu : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
  simp only [P, collision_relative, norm_smul, hu, mul_one,
    Real.norm_of_nonneg (norm_nonneg _), gainTerm]

private theorem gain_set (k : Kernel) (hb : BorelGas f) :
    MeasurableSet {p : ℝ × Vel × Vel |
      Integrable (gainTerm k (f p.1 p.2.1) (f p.1 p.2.1) p.2.2) collisionMeasure} := by
  let G (p : ℝ × Vel × Vel) := gainTerm k (f p.1 p.2.1) (f p.1 p.2.1) p.2.2
  have hG : Measurable (Function.uncurry G) :=
    gainTerm_measurable k (f := f) (g := f) hb hb
  exact measurableSet_integrable hG.stronglyMeasurable

private theorem gain_slice {t : ℝ} (hb : BorelGas f)
    (hn : ∀ x v, 0 ≤ f t x v) (hc : Conserved k d f t) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume,
      Integrable (gainTerm k (f t z.1) (f t z.1) z.2) collisionMeasure := by
  have hm : Integrable (fun z : Vel × Vel => f t z.1 z.2) (volume.prod volume) := by
    simpa only [one_mul] using hc.1.1
  have hi : Integrable (fun z : Vel × Vel => bracket z.2 ^ 2 * f t z.1 z.2)
      (volume.prod volume) := by
    simp only [bracket_sq, add_mul, one_mul]
    exact hm.add hc.2.2.1
  have hm' : Measurable (fun z : Vel × Vel => (t, z)) := by fun_prop
  have hs : MeasurableSet {z : Vel × Vel |
      Integrable (gainTerm k (f t z.1) (f t z.1) z.2) collisionMeasure} := hm' (gain_set k hb)
  refine (Measure.ae_prod_iff_ae_ae hs).mpr ?_
  filter_upwards [hi.prod_right_ae] with x hx
  have hx' : Measurable (f t x) :=
    hb.comp (show Measurable (fun w : Vel => (t,x,w)) by fun_prop)
  exact gain_velocity_ae k hx' (hn x) hx

/-- Conservation of mass and energy implies absolute convergence of the
gain integral at almost every time on almost every free characteristic. -/
theorem gain_on_lines (hb : BorelGas f) (hn : ∀ t x v, 0 ≤ f t x v)
    (hc : ∀ t ∈ Icc 0 T, Conserved k d f t) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Integrable (gainTerm k (f t (z.1 + t • z.2)) (f t (z.1 + t • z.2)) z.2)
        collisionMeasure := by
  have hm' : Measurable (fun p : (Vel × Vel) × ℝ =>
      (p.2, p.1.1 + p.2 • p.1.2, p.1.2)) := by fun_prop
  have hm : MeasurableSet {p : (Vel × Vel) × ℝ |
      Integrable (gainTerm k (f p.2 (p.1.1 + p.2 • p.1.2))
        (f p.2 (p.1.1 + p.2 • p.1.2)) p.1.2) collisionMeasure} := hm' (gain_set k hb)
  refine (Measure.ae_ae_comm hm).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (measurePreserving_flight_shear t).quasiMeasurePreserving.ae
    (gain_slice hb (hn t) (hc t ht))

end BoltzmannBlowup.Comparison
