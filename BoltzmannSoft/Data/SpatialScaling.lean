module

public import BoltzmannSoft.Data.PhysicalSlice

/-!
# Two-sided spatial Sobolev scaling at every nonnegative order

Section 1.2, after `eq:sob` (1.4). Rescale the spatial Fourier variable by D(V).
The normalised integrand lies between two universal Gaussian profiles
with polynomial weights. This gives the claimed comparison constants in
`datum_spatial_slice_scaling`, uniform in the kernel, amplitude and velocity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped FourierTransform

namespace BoltzmannSoft

namespace SliceScaling

/-- The normalised Fourier integrand at inverse squared width q. -/
def normalized (s q : ℝ) (y : Vel) : ℝ :=
  (q + ‖y‖ ^ 2) ^ s * (π / (q + 1)) ^ 3 * exp (-2 * π ^ 2 * ‖y‖ ^ 2 / (q + 1))

/-- Universal lower profile, strictly positive away from zero. -/
def lower (s : ℝ) (y : Vel) : ℝ :=
  (‖y‖ ^ 2) ^ s * (π / 2) ^ 3 * exp (-2 * π ^ 2 * ‖y‖ ^ 2)

/-- Universal integrable upper profile. -/
def upper (s : ℝ) (y : Vel) : ℝ :=
  ((1+s) ^ s * π ^ 3) * exp (-(‖y‖ ^ 2))

private theorem weight_le {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    (1+x) ^ s ≤ (1+s) ^ s * exp x := by
  have h : 1+x ≤ (1+s) * exp (x / (1+s)) := by
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x / (1+s)))
      (by positivity : 0 ≤ 1+s)
    rw [mul_add, mul_div_cancel₀ _ (by positivity)] at ht
    linarith only [ht, hs]
  apply (Real.rpow_le_rpow (by positivity) h hs).trans
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [hx]

/-- The rescaled Gaussian is bounded above and below independently
of its original width. The exponent s may be arbitrarily large. -/
theorem normalized_bounds {s q : ℝ} (hs : 0 ≤ s) (hq : q ∈ Set.Icc (0:ℝ) 1) (y : Vel) :
    lower s y ≤ normalized s q y ∧ normalized s q y ≤ upper s y := by
  obtain ⟨hq₀,hq₁⟩ := hq
  have hx : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
  have hπ := Real.pi_pos
  have hw := (Real.rpow_le_rpow (by positivity) (add_le_add_left hq₁ (‖y‖ ^ 2)) hs).trans
    (weight_le hs hx)
  have he : exp (-2 * π ^ 2 * ‖y‖ ^ 2 / (q + 1)) ≤ exp (-2 * ‖y‖ ^ 2) := by
    rw [Real.exp_le_exp, div_le_iff₀ (by positivity)]
    have hp : q + 1 ≤ π ^ 2 := by nlinarith only [hq₁, Real.pi_gt_d2]
    nlinarith only [mul_le_mul_of_nonneg_right hp hx]
  unfold lower normalized upper
  constructor
  · refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity)) ?_
      (by positivity) (by positivity)
    · exact Real.rpow_le_rpow hx (le_add_of_nonneg_left hq₀) hs
    · exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hπ.le (by positivity) (by linarith)) _
    · rw [Real.exp_le_exp, le_div_iff₀ (by positivity)]
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg π) hx) hq₀]
  · have hp : (π / (q + 1)) ^ 3 ≤ π ^ 3 := by
      gcongr
      exact div_le_self hπ.le (by linarith)
    refine (mul_le_mul (mul_le_mul hw hp (by positivity) (by positivity)) he
      (by positivity) (by positivity)).trans_eq ?_
    rw [show -2 * ‖y‖ ^ 2 = -(‖y‖ ^ 2) + -(‖y‖ ^ 2) by ring, Real.exp_add, Real.exp_neg]
    have h := Real.exp_pos (‖y‖ ^ 2)
    field_simp

private theorem normalized_nonneg {s q : ℝ} (hq : 0 ≤ q) (y : Vel) : 0 ≤ normalized s q y := by
  unfold normalized
  positivity

private theorem upper_integrable (s : ℝ) : Integrable (upper s) := by
  have h : Integrable (fun y : Vel => exp (-(‖y‖ ^ 2))) := by
    simpa only [sub_zero, one_smul] using
      integrable_focusing_gaussian (by norm_num : (0 : ℝ) < 1)
  exact h.const_mul _

/-- The normalised integrands are integrable for every permissible q. -/
theorem normalized_integrable {s q : ℝ} (hs : 0 ≤ s) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    Integrable (normalized s q) := by
  refine (upper_integrable s).mono' (by unfold normalized; fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (normalized_nonneg hq.1 y)]
  exact (normalized_bounds hs hq y).2

private theorem lower_integrable {s : ℝ} (hs : 0 ≤ s) : Integrable (lower s) := by
  have ht : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine (normalized_integrable hs ht).mono' (by unfold lower; fun_prop)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ lower s y by unfold lower; positivity)]
  exact (normalized_bounds hs ht y).1

/-- The normalised spatial energy is bounded away from zero and infinity
by constants depending only on s. -/
theorem integral_bounds {s q : ℝ} (hs : 0 ≤ s) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    0 < (∫ y, lower s y) ∧ 0 < (∫ y, upper s y) ∧
    (∫ y, lower s y) ≤ (∫ y, normalized s q y) ∧
    (∫ y, normalized s q y) ≤ (∫ y, upper s y) := by
  have hl := integral_mono (lower_integrable hs) (normalized_integrable hs hq)
    (fun y => (normalized_bounds hs hq y).1)
  have hu := integral_mono (normalized_integrable hs hq) (upper_integrable s)
    (fun y => (normalized_bounds hs hq y).2)
  have hp : 0 < ∫ y, lower s y := by
    obtain ⟨x,hx⟩ := exists_ne (0 : Vel)
    have hn := norm_pos_iff.mpr hx
    apply integral_pos_of_integrable_nonneg_ne_zero (x := x) _ (lower_integrable hs)
    · intro y
      unfold lower
      positivity
    · unfold lower
      positivity
    · unfold lower
      fun_prop
  exact ⟨hp,hp.trans_le (hl.trans hu),hl,hu⟩

private theorem rescale_factors {D : ℝ} (hD : 0 < D) (s : ℝ) (y : Vel) :
    (1 + ‖D • y‖ ^ 2) ^ s * ((π / (1 + D ^ 2)) ^ 3 *
        exp (-2 * π ^ 2 * ‖D • y‖ ^ 2 / (1 + D ^ 2))) =
      D ^ (2 * s - 6) * normalized s (D ^ 2)⁻¹ y := by
  have hs : 1 + ‖D • y‖ ^ 2 = D ^ 2 * ((D ^ 2)⁻¹ + ‖y‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hD.le, mul_pow, mul_add, mul_inv_cancel₀ (by positivity)]
  have hp : π / (1 + D ^ 2) = π / ((D ^ 2)⁻¹ + 1) / D ^ 2 := by field_simp
  have he : -2 * π ^ 2 * ‖D • y‖ ^ 2 / (1 + D ^ 2) =
      -2 * π ^ 2 * ‖y‖ ^ 2 / ((D ^ 2)⁻¹ + 1) := by
    rw [norm_smul, Real.norm_of_nonneg hD.le, mul_pow]
    field_simp
  rw [hs, he, hp, Real.mul_rpow (by positivity) (by positivity), Real.rpow_sub hD,
    Real.rpow_mul hD.le, Real.rpow_ofNat, Real.rpow_ofNat, normalized]
  ring

/-- Exact identity on rescaling the Fourier variable by the Gaussian width. -/
theorem scaled_energy (k : Kernel) (d s : ℝ) (v y : Vel) :
    spatialEnergy s (fun z => datum k d z.1 z.2) (width k v • y,v) =
      (d ^ 2 * (profile k v ^ 2 * width k v ^ (2 * s - 6))) *
        normalized s (width k v ^ 2)⁻¹ y := by
  rw [datum_spatialEnergy_eq, sheared_fourier_sq]
  have h := rescale_factors (width_pos k v) s y
  linear_combination (d * profile k v) ^ 2 * h

/-- Scaling gives exactly three powers of the width in the spatial integral. -/
theorem integral_scaled_energy (k : Kernel) (d : ℝ) {s : ℝ} (hs : 0 ≤ s) (v : Vel) :
    Integrable (fun ξ : Vel => spatialEnergy s (fun z => datum k d z.1 z.2) (ξ,v)) ∧
      (∫ ξ : Vel, spatialEnergy s (fun z => datum k d z.1 z.2) (ξ,v)) =
        d ^ 2 * (profile k v ^ 2 * width k v ^ (2 * s - 3)) *
          ∫ y, normalized s (width k v ^ 2)⁻¹ y := by
  let D := width k v
  let G := fun ξ : Vel => spatialEnergy s (fun z => datum k d z.1 z.2) (ξ,v)
  have hD : 0 < D := width_pos k v
  have hq : (D ^ 2)⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (width_ge_one k v))⟩
  have he : (fun y => G (D • y)) = fun y => (d ^ 2 * (profile k v ^ 2 * D ^ (2 * s - 6))) *
      normalized s (D ^ 2)⁻¹ y := funext (scaled_energy k d s v)
  refine ⟨(integrable_comp_smul_iff volume G hD.ne').mp ?_, ?_⟩
  · rw [he]
    exact (normalized_integrable hs hq).const_mul _
  · have h := Measure.integral_comp_smul volume G D
    rw [he, integral_const_mul, show Module.finrank ℝ Vel = 3 by simp [Vel],
      smul_eq_mul, abs_of_nonneg (by positivity)] at h
    have h₁ : D ^ (2 * s - 3) = D ^ (2 * s - 6) * D ^ 3 := by
      rw [← Real.rpow_ofNat D 3, ← Real.rpow_add hD]
      congr 1
      ring
    change (∫ ξ, G ξ) = d ^ 2 * (profile k v ^ 2 * D ^ (2 * s - 3)) * ∫ y, normalized s (D ^ 2)⁻¹ y
    rw [h₁]
    have ht := congrArg (fun z => D ^ 3 * z) h.symm
    simp only [mul_inv_cancel_left₀ (by positivity : D ^ 3 ≠ 0)] at ht
    rw [ht]
    ring

end SliceScaling

open SliceScaling

/-- Two-sided scaling of the physical spatial H^s norm squared as claimed
in §1.2. Both constants are independent of k, d and v. -/
theorem datum_spatial_slice_scaling {s : ℝ} (hs : 0 ≤ s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (k : Kernel) (d : ℝ) (v : Vel),
      Integrable (fun ξ : Vel => spatialEnergy s (fun z => datum k d z.1 z.2) (ξ,v)) ∧
      c * (d ^ 2 * (profile k v ^ 2 * width k v ^ (2 * s - 3))) ≤
        (∫ ξ : Vel, spatialEnergy s (fun z => datum k d z.1 z.2) (ξ,v)) ∧
      (∫ ξ : Vel, spatialEnergy s (fun z => datum k d z.1 z.2) (ξ,v)) ≤
        C * (d ^ 2 * (profile k v ^ 2 * width k v ^ (2 * s - 3))) := by
  obtain ⟨hl,hu,_⟩ := integral_bounds hs (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  refine ⟨_,_,hl,hu,fun k d v => ?_⟩
  have hD := width_pos k v
  have hq : (width k v ^ 2)⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (width_ge_one k v))⟩
  obtain ⟨_,_,ha,hb⟩ := integral_bounds hs hq
  obtain ⟨hi,he⟩ := integral_scaled_energy k d hs v
  refine ⟨hi, ?_⟩
  rw [he, mul_comm (d ^ 2 * _)]
  exact ⟨mul_le_mul_of_nonneg_right ha (by positivity), mul_le_mul_of_nonneg_right hb (by positivity)⟩

end BoltzmannSoft
