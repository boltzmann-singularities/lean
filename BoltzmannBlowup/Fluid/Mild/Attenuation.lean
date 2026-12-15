module

public import BoltzmannBlowup.Fluid.Mild.Spatial
public import BoltzmannBlowup.Fluid.Mild.NarrowFlight
public import BoltzmannBlowup.Fluid.Expansion.Gaussian

/-!
# Attenuation of fast particles

Section 6, `sec:conclude` and `eq:error`. After subtracting the
Maxwellian's unit density, the broad component has spatial decay. The
narrow component is integrated first on the moving characteristic.
Theorem `attenuation` gives a uniform estimate on the defect in the
action, with exponent b in the output velocity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

variable {ε T U B c δ a : ℝ} {G : ℝ → Gas} {H F : Gas} {bounded : Bool}

/-- Subtracting the Maxwellian leaves a broad and a narrow component. -/
theorem fluctuation_profiles (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hg : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hf : Perturbation ε T U B c δ bounded (G a) H F) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc 0 U, ∀ x v,
      |F t x v - M v| ≤ D * broad (9 / 2) transportB x v +
        B * δ * narrow ε T decayP t x v := by
  obtain ⟨A,hA,h⟩ := hg.spatial
  refine ⟨A + B * δ, by positivity, fun t ht x v => ?_⟩
  have hx := bracket_pos x
  have hv := bracket_pos v
  have he : |G a t x v - M v| ≤ A * broad (9 / 2) transportB x v := by
    refine (h _ ha t ht x v).trans ?_
    rw [mul_right_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (rapid_spatial t x v)) hA.le
    rw [← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (decay_mono transportB_lt_one.le _) (by positivity)
  have hR := hf.remainder_bound t ht x v
  have hP := hf.pulse_bound t ht x v
  rw [show F t x v - M v = (G a t x v - M v) + remainder ε T (G a) H F t x v +
    pulse ε T H F t x v by simp only [remainder, Pi.sub_apply]; ring, add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add he hR)) hP)

/-- Local density error with spatial decay for everything except the narrow mass. -/
theorem density_profiles (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T + 1)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hg : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hf : Perturbation ε T U B c δ bounded (G a) H F) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ regularTimes T U, ∀ x,
      |rho F t x - 1| ≤ D * bracket x ^ (-transportB) +
        B * δ * mass (narrow ε T decayP t x) := by
  obtain ⟨A,hA,h⟩ := fluctuation_profiles hB hδ hg ha hf
  obtain ⟨C,hC,hc⟩ := broad_mass transportB_pos.le
    (by norm_num [transportB] : 3 + transportB < 9 / 2)
  obtain ⟨_,_,hn⟩ := narrow_mass_time hε hT
    (by norm_num [decayQ,decayP] : decayQ ≤ decayP) (by norm_num [decayP])
  obtain ⟨_,k⟩ := kernel_bounds hε hT hU
  refine ⟨A * C,by positivity,fun t ht x => ?_⟩
  have hi := (k.number hB hf.toSolution.weighted ht x).integrable
    (hf.toSolution.weighted.joint.measurable ht.1 x)
  have hp : IntegralBound volume (narrow ε T decayP t x) (mass (narrow ε T decayP t x)) :=
    IntegralBound.of_nonneg (fun _ => (narrow_pos _ _ _ _ _ _).le)
      ((hn t (Icc_subset_Icc le_rfl hU ht.1) ht.2 x).integrable
        (measurable_narrow _ _ _ _ _)) le_rfl
  have hr := ((hc x).const_mul hA.le).add (hp.const_mul (mul_nonneg hB hδ))
    ((measurable_broad _ _ _).const_mul A)
  unfold rho mass
  rw [← integral_M, ← integral_sub hi integrable_M, mul_assoc A]
  exact (hr.mono (h t ht.1 x)).abs_le

/-- The characteristic density error integrates to the action minus time. -/
theorem action_defect (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T + 1)
    (hB : 0 ≤ B) (hf : Weighted ε T U B F)
    {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    action ε F t x v - t = ∫ s in Icc 0 t, (rho F s (freeX ε (s - t) x v) - 1) := by
  obtain ⟨_,k⟩ := kernel_bounds hε hT hU
  have hi : IntegrableOn (fun s => rho F s (freeX ε (s - t) x v)) (Icc 0 t) := by
    have h := ((k.density_source hε hB hf).integrable ε (freeX ε (-t) x v) v).mono_set
      (Icc_subset_Icc le_rfl ht.2)
    simpa only [freeX_add,sub_eq_add_neg] using h
  rw [integral_sub hi (integrableOn_const measure_Icc_lt_top.ne), setIntegral_const,
    Real.volume_real_Icc_of_le ht.1, smul_eq_mul, mul_one, sub_zero]
  rfl

/-- The attenuation error along the fast characteristic has b powers of
velocity decay, uniformly as the focusing time is approached. -/
theorem attenuation (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hB : 0 < B) (hδ : 0 ≤ δ)
    (hG : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hF : Perturbation ε T U B c δ bounded (G a) H F) :
    ∃ D > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ x v, |action ε F t x v - t| ≤
      D * bracket v ^ (-transportB) := by
  obtain ⟨A,hA,ha'⟩ := density_profiles hε hT.le hU hB.le hδ hG ha hF
  obtain ⟨C,hC,hc⟩ := spatial_flight_integral hε hT.le
  obtain ⟨D,hD,hd⟩ := narrow_flight_integral hε
  refine ⟨A * C + B * δ * D,by positivity,fun t ht x v => ?_⟩
  have hu : t ∈ Icc 0 U := ⟨ht.1, ht.2.le.trans hTU⟩
  have h₁ := (hc t ⟨ht.1,ht.2.le⟩ x v).const_mul hA.le
  have h₂ := (hd T t x v).const_mul (mul_nonneg hB.le hδ)
  have hm : Measurable (fun s => A * bracket (freeX ε (s - t) x v) ^ (-transportB)) := by
    unfold bracket freeX
    fun_prop
  rw [action_defect hε hT.le hU hB.le hF.toSolution.weighted hu, add_mul, mul_assoc A,
    mul_assoc (B * δ)]
  refine ((h₁.add h₂ hm).mono_ae ?_).abs_le
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (ha' s ⟨Icc_subset_Icc le_rfl hu.2 hs,(hs.2.trans_lt ht.2).ne⟩ _).trans
    (le_abs_self _)

end BoltzmannBlowup.Fluid.Mild
