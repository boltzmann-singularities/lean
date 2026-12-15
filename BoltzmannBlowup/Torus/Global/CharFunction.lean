module

public import BoltzmannBlowup.Torus.Global.APrioriBase
public import BoltzmannBlowup.Torus.Datum.Properties

/-!
# The characteristic function estimate

The estimate `apriori_char_fn` of §5.2 (`sec:global`), after [ADVW, Lemma 3]:
`|φ₀(η)| ≤ θ m` for `|η| ≥ 1`, with `θ < 1` independent of time and of the
amplitude.

* `char_datum_smul`, `char_mass_smul`, `char_energy_smul`,
  `char_entropy_smul`: `datum d = d · datum 1`, so mass, energy and entropy of
  `datum d` are those of `datum 1` rescaled. The entropy density of the datum
  is integrable since `|log datum 1| ≲ ⟨v⟩²` (`char_datum_log_integrable`).
* `char_volume_le`: the set `{|v| ≤ R, cos(η·v + α) > 1 - 1/N²}` has volume at
  most `|B_{R+2π}|/N` uniformly in `α` and `|η| ≥ 1`, by `N` disjoint
  translates along `η`.
* `char_core`: a velocity ball carries most of the mass (energy), the large
  values carry little mass (entropy, with `h log h ≥ -|v|² h - e^{-1-|v|²}`),
  and the small values on the thin set carry little mass (volume). Hence
  `Re(e^{iα} φ₀(η)) ≤ (1 - δ/4) · mass`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

private theorem char_volume_cell : volume cell = 1 := by
  have hc : cell = (WithLp.ofLp : Vel → (Fin 3 → ℝ)) ⁻¹' (Set.pi univ fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [cell]
  rw [hc, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp

private theorem char_gauss_integrable :
    Integrable (fun v : Vel => Real.exp (-1 - ‖v‖ ^ 2)) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel) (by norm_num : (0 : ℝ) < 1)
  have hi : Integrable (fun v : Vel => Real.exp (-1 * ‖v‖ ^ 2)) := by
    by_contra hn
    rw [integral_undef hn] at h
    exact (show 0 < (Real.pi / 1) ^ (Module.finrank ℝ Vel / 2 : ℝ) by positivity).ne h
  refine (hi.const_mul (Real.exp (-1))).congr (ae_of_all _ fun v => ?_)
  simp only
  rw [← Real.exp_add]; ring_nf

private theorem char_log_B (v : Vel) :
    -((4 + Real.exp 1) * bracket v ^ 2) ≤ Real.log (B v) := by
  have hV := bracket_pos v
  have hV1 : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hL := profile_log_pos v
  have hdeg : degree κ = 3 := by simp [degree, Kernel.constant]
  unfold B profile
  rw [hdeg, one_div, Real.log_inv, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hV, Real.log_rpow hL]
  have h1 : Real.log (bracket v) ≤ bracket v - 1 := Real.log_le_sub_one_of_pos hV
  have h2 : Real.log (Real.log (Real.exp 1 + bracket v)) ≤ Real.log (Real.exp 1 + bracket v) - 1 :=
    Real.log_le_sub_one_of_pos hL
  have h3 : Real.log (Real.exp 1 + bracket v) ≤ Real.exp 1 + bracket v - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have he := Real.exp_pos 1
  have hVV : bracket v ≤ bracket v ^ 2 := by nlinarith
  have hV2 : 1 ≤ bracket v ^ 2 := by nlinarith
  have he2 := mul_le_mul_of_nonneg_left hV2 he.le
  nlinarith

private theorem char_D_le (v : Vel) : D v ≤ (Real.exp 1 + 1) * bracket v := by
  have hV := bracket_pos v
  have h₁ : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hL : Real.log (Real.exp 1 + bracket v) ≤ (Real.exp 1 + 1) * bracket v := by
    linarith only [Real.log_le_sub_one_of_pos (add_pos (Real.exp_pos 1) hV),
      mul_le_mul_of_nonneg_left h₁ (Real.exp_pos 1).le]
  have hc : (Real.exp 1 + 1) ^ (1 / 24 : ℝ) ≤ Real.exp 1 + 1 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left (Real.exp_pos 1).le : 1 ≤ Real.exp 1 + 1)
      (by norm_num : (1 / 24 : ℝ) ≤ 1)
  have hp : bracket v ^ (widthExponent κ + 1 / 24) ≤ bracket v := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₁
      (by simp only [widthExponent, Kernel.constant]; norm_num : widthExponent κ + 1 / 24 ≤ 1)
  unfold D width
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (profile_log_pos v).le hL (by norm_num : (0 : ℝ) ≤ 1 / 24))
    (Real.rpow_nonneg hV.le (widthExponent κ))).trans ?_
  rw [Real.mul_rpow (by positivity) hV.le, mul_left_comm, ← Real.rpow_add hV]
  exact mul_le_mul hc hp (by positivity) (by positivity)

private theorem char_A_le (v : Vel) : A v ≤ (1 + (Real.exp 1 + 1) ^ 2) * bracket v ^ 2 := by
  have h := char_D_le v
  have hD := zero_lt_one.trans_le (one_le_D v)
  have h2 : D v ^ 2 ≤ ((Real.exp 1 + 1) * bracket v) ^ 2 := pow_le_pow_left₀ hD.le h 2
  have : 1 ≤ bracket v ^ 2 := by
    have : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    nlinarith
  unfold A
  nlinarith

/-- `datum d = d · datum 1`. -/
private theorem char_datum_smul (d : ℝ) (x v : Vel) : datum d x v = d * datum 1 x v := by
  unfold datum; rw [← tsum_mul_left]; congr 1; funext k; ring

/-- The mass is linear in the amplitude. -/
private theorem char_mass_smul (d : ℝ) : aprioriMass d = d * aprioriMass 1 := by
  unfold aprioriMass
  rw [show (fun z : Vel × Vel => datum d z.1 z.2) = fun z => d * datum 1 z.1 z.2 from
    funext fun z => char_datum_smul d _ _]
  exact integral_const_mul _ _

/-- The energy is linear in the amplitude. -/
private theorem char_energy_smul (d : ℝ) : (∫ z, ‖z.2‖ ^ 2 * datum d z.1 z.2 ∂phase) =
    d * ∫ z, ‖z.2‖ ^ 2 * datum 1 z.1 z.2 ∂phase := by
  rw [show (fun z : Vel × Vel => ‖z.2‖ ^ 2 * datum d z.1 z.2) =
      fun z => d * (‖z.2‖ ^ 2 * datum 1 z.1 z.2) from
    funext fun z => by rw [char_datum_smul d]; ring]
  exact integral_const_mul _ _

private theorem char_datum_log_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x v, |Real.log (datum 1 x v)| ≤ C * (1 + ‖v‖ ^ 2) := by
  obtain ⟨CH, hCH, hH⟩ := H_le
  refine ⟨|Real.log CH| + (4 + Real.exp 1) + 3 / 4 * (1 + (Real.exp 1 + 1) ^ 2),
    by positivity, fun x v => ?_⟩
  have hp := datum_pos one_pos x v
  have hbr : bracket v ^ 2 = 1 + ‖v‖ ^ 2 := by
    unfold bracket; rw [Real.sq_sqrt (by positivity)]
  have hup : datum 1 x v ≤ CH := by
    calc datum 1 x v ≤ 1 * H 0 x v := datum_le_H zero_le_one x v
      _ ≤ CH * B v := by rw [one_mul]; exact hH 0 x v
      _ ≤ CH * 1 := mul_le_mul_of_nonneg_left (profile_le_one κ v) hCH.le
      _ = CH := mul_one _
  have hlow : B v * Real.exp (-(3 / 4 * A v)) ≤ datum 1 x v := by
    rw [datum_eq_theta, one_mul]
    exact mul_le_mul_of_nonneg_left (exp_le_theta (A_pos v) _) (B_pos v).le
  have hl1 : Real.log (datum 1 x v) ≤ |Real.log CH| :=
    (Real.log_le_log hp hup).trans (le_abs_self _)
  have hl2 := Real.log_le_log (by have := B_pos v; positivity) hlow
  rw [Real.log_mul (B_pos v).ne' (Real.exp_pos _).ne', Real.log_exp] at hl2
  have hB := char_log_B v
  have hA := char_A_le v
  rw [hbr] at hB hA
  have hv : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have ha := abs_nonneg (Real.log CH)
  have k1 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv : (1 : ℝ) ≤ 1 + ‖v‖ ^ 2) ha
  have h4 : 0 ≤ (4 + Real.exp 1) * (1 + ‖v‖ ^ 2) := by positivity
  have h5 : 0 ≤ (1 + (Real.exp 1 + 1) ^ 2) * (1 + ‖v‖ ^ 2) := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- The entropy density of `datum 1` is integrable. -/
private theorem char_datum_log_integrable :
    Integrable (fun z : Vel × Vel => datum 1 z.1 z.2 * Real.log (datum 1 z.1 z.2)) phase := by
  obtain ⟨C, hC, hb⟩ := char_datum_log_bound
  have hm : Measurable (fun z : Vel × Vel => datum 1 z.1 z.2) := (datum_continuous 1).measurable
  refine (((datum_integrable zero_le_one).add (datum_energy_phase zero_le_one)).const_mul C).mono'
    (hm.mul hm.log).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hp := datum_pos one_pos z.1 z.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  calc _ ≤ datum 1 z.1 z.2 * (C * (1 + ‖z.2‖ ^ 2)) := mul_le_mul_of_nonneg_left (hb _ _) hp.le
    _ = _ := by simp only [Pi.add_apply]; ring

/-- The datum entropy in terms of the unit-amplitude data. -/
private theorem char_entropy_smul {d : ℝ} (hd : 0 < d) :
    datumEntropy d = d * datumEntropy 1 + Real.log d * (d * aprioriMass 1) := by
  have e : (fun z : Vel × Vel => datum d z.1 z.2 * Real.log (datum d z.1 z.2)) =
      fun z => d * (datum 1 z.1 z.2 * Real.log (datum 1 z.1 z.2)) +
        (Real.log d * d) * datum 1 z.1 z.2 := by
    funext z; rw [char_datum_smul d, Real.log_mul hd.ne' (datum_pos one_pos _ _).ne']; ring
  unfold datumEntropy aprioriMass
  rw [e, integral_add (char_datum_log_integrable.const_mul d)
    ((datum_integrable zero_le_one).const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- The unit-amplitude datum has positive mass. -/
private theorem char_mass_pos : 0 < aprioriMass 1 := by
  unfold aprioriMass
  have hnn : (0 : Vel × Vel → ℝ) ≤ fun z => datum 1 z.1 z.2 :=
    fun z => (datum_pos one_pos z.1 z.2).le
  rw [integral_pos_iff_support_of_nonneg hnn (datum_integrable zero_le_one)]
  have : Function.support (fun z : Vel × Vel => datum 1 z.1 z.2) = univ :=
    Set.eq_univ_of_forall fun z => (datum_pos one_pos z.1 z.2).ne'
  rw [this, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, char_volume_cell,
    one_mul]
  exact pos_iff_ne_zero.mpr (by simp)

private theorem char_cos_sub {a b δ : ℝ} (hδ : δ ≤ 1 / 2) (ha : 1 - δ < Real.cos a)
    (hb : 1 - δ < Real.cos b) : 1 - 4 * δ ≤ Real.cos (a - b) := by
  rw [Real.cos_sub]
  have sa := Real.sin_sq_add_cos_sq a
  have sb := Real.sin_sq_add_cos_sq b
  have ca := Real.cos_le_one a
  have cb := Real.cos_le_one b
  have h1 : 0 ≤ (Real.cos a - (1 - δ)) * (Real.cos b - (1 - δ)) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (Real.cos a - (1 - δ)) * (Real.cos a + (1 - δ)) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (Real.cos b - (1 - δ)) * (Real.cos b + (1 - δ)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (Real.sin a + Real.sin b)]

private theorem char_sin_grid {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    2 / (N : ℝ) ≤ Real.sin (Real.pi * k / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkN' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
  have hπ := Real.pi_pos
  rcases le_or_gt (Real.pi * k / N) (Real.pi / 2) with h | h
  · have := Real.mul_le_sin (by positivity) h
    calc 2 / (N : ℝ) ≤ 2 / Real.pi * (Real.pi * k / N) := by
          rw [show 2 / Real.pi * (Real.pi * k / N) = 2 * k / N by field_simp]
          gcongr; linarith
      _ ≤ _ := this
  · rw [← Real.sin_pi_sub]
    have h0 : 0 ≤ Real.pi - Real.pi * k / N := by
      rw [sub_nonneg, div_le_iff₀ hN]; nlinarith
    have := Real.mul_le_sin h0 (by linarith)
    calc 2 / (N : ℝ) ≤ 2 / Real.pi * (Real.pi - Real.pi * k / N) := by
          rw [show 2 / Real.pi * (Real.pi - Real.pi * k / N) = 2 * (N - k) / N by field_simp]
          gcongr; linarith
      _ ≤ _ := this

private theorem char_cos_grid {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    Real.cos (2 * Real.pi * k / N) ≤ 1 - 8 / (N : ℝ) ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs := char_sin_grid hk hkN
  have h2 : 2 * Real.pi * k / N = 2 * (Real.pi * k / N) := by ring
  rw [h2, Real.cos_two_mul, Real.cos_sq']
  have : 4 / (N : ℝ) ^ 2 ≤ Real.sin (Real.pi * k / N) ^ 2 := by
    calc 4 / (N : ℝ) ^ 2 = (2 / N) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hs 2
  have e : 8 / (N : ℝ) ^ 2 = 2 * (4 / (N : ℝ) ^ 2) := by ring
  linarith

private theorem char_cos_grid' {N i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    Real.cos (2 * Real.pi * i / N - 2 * Real.pi * j / N) ≤ 1 - 8 / (N : ℝ) ^ 2 := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := char_cos_grid (N := N) (k := j - i) (by omega) (by omega)
    rw [← Real.cos_neg]
    convert this using 2
    push_cast [Nat.cast_sub h.le]
    ring
  · have := char_cos_grid (N := N) (k := i - j) (by omega) (by omega)
    convert this using 2
    push_cast [Nat.cast_sub h.le]
    ring

private theorem char_entropy_lower (h a : ℝ) (hh : 0 < h) :
    0 ≤ h * Real.log h + a * h + Real.exp (-1 - a) := by
  have hu : 0 < h * Real.exp (1 + a) := mul_pos hh (Real.exp_pos _)
  have key := Real.one_sub_inv_le_log_of_pos hu
  rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at key
  have hinv : h * (h * Real.exp (1 + a))⁻¹ = Real.exp (-1 - a) := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul, ← Real.exp_neg]; ring_nf
  have := mul_le_mul_of_nonneg_left key hh.le
  rw [mul_sub, mul_one, hinv] at this
  nlinarith

/-- The set where `cos(η·v + α) > 1 - 1/N²` inside the ball of radius `R` has
volume at most `|B_{R+2π}|/N` for `|η| ≥ 1`: its translates by
`(2πj/N) η/|η|²`, `j < N`, are disjoint and lie in `B_{R+2π}`. -/
theorem char_volume_le (N : ℕ) (hN : 2 ≤ N) (η : Vel) (hη : 1 ≤ ‖η‖) (α R : ℝ) :
    (N : ℝ≥0∞) * volume ({v : Vel | 1 - 1 / (N : ℝ) ^ 2 < Real.cos (⟪η, v⟫ + α)} ∩
      Metric.closedBall 0 R) ≤ volume (Metric.closedBall (0 : Vel) (R + 2 * Real.pi)) := by
  set T := {v : Vel | 1 - 1 / (N : ℝ) ^ 2 < Real.cos (⟪η, v⟫ + α)} ∩ Metric.closedBall 0 R
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hη0 : 0 < ‖η‖ := by linarith
  have hTm : MeasurableSet T :=
    (isOpen_lt continuous_const (Real.continuous_cos.comp
      ((continuous_const.inner continuous_id).add continuous_const))).measurableSet.inter
      Metric.isClosed_closedBall.measurableSet
  let u : ℕ → Vel := fun j => ((2 * Real.pi * j / N) / ‖η‖ ^ 2) • η
  let f : ℕ → Set Vel := fun j => (fun v => v + -u j) ⁻¹' T
  have hinner : ∀ j v, ⟪η, v + -u j⟫ = ⟪η, v⟫ - 2 * Real.pi * j / N := by
    intro j v
    simp only [u, inner_add_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hu : ∀ j < N, ‖u j‖ ≤ 2 * Real.pi := by
    intro j hj
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj.le
    simp only [u, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    rw [show 2 * Real.pi * j / N / ‖η‖ ^ 2 * ‖η‖ = 2 * Real.pi * (j / N) / ‖η‖ by
      field_simp]
    rw [div_le_iff₀ hη0]
    have : (j : ℝ) / N ≤ 1 := (div_le_one hNp).mpr hj'
    have hπ := Real.pi_pos
    nlinarith
  have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint f := by
    intro i hi j hj hij
    simp only [Finset.coe_range, mem_Iio] at hi hj
    refine Set.disjoint_left.mpr fun v hvi hvj => ?_
    simp only [f, T, mem_preimage, mem_inter_iff, mem_ofPred_eq, hinner] at hvi hvj
    have := char_cos_sub (by
      rw [div_le_iff₀ (by positivity)]; nlinarith) hvi.1 hvj.1
    have h2 := char_cos_grid' hj hi (Ne.symm hij)
    have e : ⟪η, v⟫ - 2 * Real.pi * i / N + α - (⟪η, v⟫ - 2 * Real.pi * j / N + α) =
      2 * Real.pi * j / N - 2 * Real.pi * i / N := by ring
    rw [e] at this
    have : (0 : ℝ) < 4 / (N : ℝ) ^ 2 := by positivity
    have e2 : 4 * (1 / (N : ℝ) ^ 2) = 4 / (N : ℝ) ^ 2 := by ring
    have e3 : 8 / (N : ℝ) ^ 2 = 2 * (4 / (N : ℝ) ^ 2) := by ring
    linarith
  have hfm : ∀ j ∈ Finset.range N, MeasurableSet (f j) := fun j _ =>
    hTm.preimage (measurable_id.add_const _)
  have hsub : (⋃ j ∈ Finset.range N, f j) ⊆ Metric.closedBall (0 : Vel) (R + 2 * Real.pi) := by
    intro v hv
    simp only [mem_iUnion, Finset.mem_range] at hv
    obtain ⟨j, hj, hv⟩ := hv
    have hb : v + -u j ∈ Metric.closedBall (0 : Vel) R := hv.2
    rw [mem_closedBall_zero_iff] at hb ⊢
    calc ‖v‖ = ‖(v + -u j) + u j‖ := by congr 1; abel
      _ ≤ ‖v + -u j‖ + ‖u j‖ := norm_add_le _ _
      _ ≤ R + 2 * Real.pi := add_le_add hb (hu j hj)
  calc (N : ℝ≥0∞) * volume T = ∑ j ∈ Finset.range N, volume (f j) := by
        simp [f, measure_preimage_add_right]
    _ = volume (⋃ j ∈ Finset.range N, f j) := (measure_biUnion_finset hdisj hfm).symm
    _ ≤ _ := measure_mono hsub


/-! ### The pointwise inequality -/

private theorem char_pointwise {g d c δ ρ R ℓ ι e : ℝ} (hg : 0 < g) (hd : 0 < d) (hc1 : c ≤ 1)
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hR : 0 < R) (hℓ : 0 < ℓ) (hι : 0 ≤ ι)
    (hS : 1 - δ < c → ρ ≤ R ^ 2 → ι = 1) (he : e = Real.exp (-1 - ρ)) :
    g * c ≤ (1 - δ) * g + δ * (ρ * g / R ^ 2 + Real.exp ℓ * d * ι +
      (g * Real.log g - Real.log d * g + ρ * g + d * e) / ℓ) := by
  have hgd : 0 < g / d := div_pos hg hd
  have hlog : Real.log (g / d) = Real.log g - Real.log d := Real.log_div hg.ne' hd.ne'
  have hQ' := char_entropy_lower (g / d) ρ hgd
  rw [hlog] at hQ'
  have hQe : g * Real.log g - Real.log d * g + ρ * g + d * e =
      d * (g / d * (Real.log g - Real.log d) + ρ * (g / d) + Real.exp (-1 - ρ)) := by
    rw [he]; field_simp
  have hQ : 0 ≤ g * Real.log g - Real.log d * g + ρ * g + d * e := by
    rw [hQe]; exact mul_nonneg hd.le hQ'
  have he0 : 0 ≤ e := he ▸ (Real.exp_pos _).le
  have hR2 : 0 < R ^ 2 := by positivity
  have t1 : 0 ≤ ρ * g / R ^ 2 := by positivity
  have t2 : 0 ≤ Real.exp ℓ * d * ι := by positivity
  have t3 : 0 ≤ (g * Real.log g - Real.log d * g + ρ * g + d * e) / ℓ := div_nonneg hQ hℓ.le
  set X := ρ * g / R ^ 2 + Real.exp ℓ * d * ι +
      (g * Real.log g - Real.log d * g + ρ * g + d * e) / ℓ with hX
  have hX0 : 0 ≤ X := by linarith
  by_cases hc : 1 - δ < c
  · have hgX : g ≤ X := by
      by_cases hρR : ρ ≤ R ^ 2
      · have hι1 := hS hc hρR
        by_cases hgL : g ≤ Real.exp ℓ * d
        · rw [hι1, mul_one] at t2; rw [hX, hι1, mul_one]; linarith
        · push Not at hgL
          have hl : ℓ < Real.log g - Real.log d := by
            rw [← hlog, Real.lt_log_iff_exp_lt hgd, lt_div_iff₀ hd]; exact hgL
          have h1 : g * ℓ ≤ g * Real.log g - Real.log d * g + ρ * g + d * e := by
            have := mul_le_mul_of_nonneg_left hl.le hg.le
            have : 0 ≤ ρ * g := by positivity
            have : 0 ≤ d * e := by positivity
            nlinarith
          have h2 : g ≤ (g * Real.log g - Real.log d * g + ρ * g + d * e) / ℓ := by
            rw [le_div_iff₀ hℓ]; linarith
          linarith
      · push Not at hρR
        have : g ≤ ρ * g / R ^ 2 := by
          rw [le_div_iff₀ hR2]; nlinarith
        linarith
    nlinarith
  · push Not at hc
    nlinarith

/-- A five-term linear combination of integrable functions. -/
private theorem char_integral_lin {μ : Measure (Vel × Vel)} {f₁ f₂ f₃ f₄ f₅ : Vel × Vel → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (h₅ : Integrable f₅ μ) (c₁ c₂ c₃ c₄ c₅ : ℝ) :
    Integrable (fun z => c₁ * f₁ z + c₂ * f₂ z + c₃ * f₃ z + c₄ * f₄ z + c₅ * f₅ z) μ ∧
    ∫ z, (c₁ * f₁ z + c₂ * f₂ z + c₃ * f₃ z + c₄ * f₄ z + c₅ * f₅ z) ∂μ =
      c₁ * (∫ z, f₁ z ∂μ) + c₂ * (∫ z, f₂ z ∂μ) + c₃ * (∫ z, f₃ z ∂μ) +
        c₄ * (∫ z, f₄ z ∂μ) + c₅ * ∫ z, f₅ z ∂μ := by
  have i1 := h₁.const_mul c₁
  have i2 := h₂.const_mul c₂
  have i3 := h₃.const_mul c₃
  have i4 := h₄.const_mul c₄
  have i5 := h₅.const_mul c₅
  have j2 : Integrable (fun z => c₁ * f₁ z + c₂ * f₂ z) μ := i1.add i2
  have j3 : Integrable (fun z => c₁ * f₁ z + c₂ * f₂ z + c₃ * f₃ z) μ := j2.add i3
  have j4 : Integrable (fun z => c₁ * f₁ z + c₂ * f₂ z + c₃ * f₃ z + c₄ * f₄ z) μ := j3.add i4
  refine ⟨j4.add i5, ?_⟩
  rw [integral_add j4 i5, integral_add j3 i4,
    integral_add j2 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- The characteristic function estimate for an abstract normalised family:
mass `d m`, energy at most `d E`, relative entropy at most `d K`. -/
theorem char_core {m E K : ℝ} (hm : 0 < m) : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ d : ℝ, 0 < d →
    ∀ g : Vel → Vel → ℝ, (∀ x v, 0 < g x v) →
    Integrable (fun z : Vel × Vel => g z.1 z.2) phase →
    Integrable (fun z : Vel × Vel => ‖z.2‖ ^ 2 * g z.1 z.2) phase →
    Integrable (fun z : Vel × Vel => g z.1 z.2 * Real.log (g z.1 z.2)) phase →
    (∫ z, g z.1 z.2 ∂phase) = d * m →
    (∫ z, ‖z.2‖ ^ 2 * g z.1 z.2 ∂phase) ≤ d * E →
    (∫ z, g z.1 z.2 * Real.log (g z.1 z.2) ∂phase) - Real.log d * (d * m) ≤ d * K →
    ∀ η : Vel, 1 ≤ ‖η‖ → ‖fourierSlice g 0 η‖ ≤ θ * (d * m) := by
  have : IsFiniteMeasure (volume.restrict cell) :=
    ⟨by rw [Measure.restrict_apply_univ, char_volume_cell]; exact ENNReal.one_lt_top⟩
  have hcell : (volume.restrict cell).real univ = 1 := by
    simp [Measure.real, char_volume_cell]
  set G := ∫ v : Vel, Real.exp (-1 - ‖v‖ ^ 2) with hG
  set R : ℝ := 4 * |E| / m + 1 with hR
  set ℓ : ℝ := 4 * |K + E + G| / m + 1 with hℓ
  set L : ℝ := Real.exp ℓ with hL
  set V₀ : ℝ := (volume (Metric.closedBall (0 : Vel) (R + 2 * Real.pi))).toReal with hV₀
  set N : ℕ := ⌈4 * L * V₀ / m⌉₊ + 2 with hN
  set δ : ℝ := 1 / (N : ℝ) ^ 2 with hδ
  have hR1 : 1 ≤ R := by have : 0 ≤ 4 * |E| / m := by positivity
                         linarith
  have hℓ1 : 1 ≤ ℓ := by have : 0 ≤ 4 * |K + E + G| / m := by positivity
                         linarith
  have hN2 : 2 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNge : 4 * L * V₀ / m ≤ N := by
    have := Nat.le_ceil (4 * L * V₀ / m)
    rw [hN]; push_cast; linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨1 - δ / 4, by linarith, by linarith, ?_⟩
  intro d hd g hg hgi hEi hHi hmass hen hent η hη
  set a := Complex.arg (fourierSlice g 0 η) with ha
  set T := {v : Vel | 1 - 1 / (N : ℝ) ^ 2 < Real.cos (⟪η, v⟫ + a)} ∩
    Metric.closedBall (0 : Vel) R with hT
  have hTm : MeasurableSet T :=
    (isOpen_lt continuous_const (Real.continuous_cos.comp
      ((continuous_const.inner continuous_id).add continuous_const))).measurableSet.inter
      Metric.isClosed_closedBall.measurableSet
  have hTvol := char_volume_le N hN2 η hη a R
  have hball : volume (Metric.closedBall (0 : Vel) (R + 2 * Real.pi)) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hTfin : volume T ≠ ⊤ :=
    ne_top_of_le_ne_top hball (measure_mono (inter_subset_right.trans
      (Metric.closedBall_subset_closedBall (by linarith [Real.pi_pos]))))
  have hVT : (N : ℝ) * (volume T).toReal ≤ V₀ := by
    have := ENNReal.toReal_mono hball hTvol
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  -- the Fourier integrand
  let F : Vel × Vel → ℂ := fun z =>
    Complex.exp (-(((2 * Real.pi * ⟪lat 0, z.1⟫ + ⟪η, z.2⟫ : ℝ) : ℂ)) * Complex.I) *
      (g z.1 z.2 : ℂ)
  have hFi : Integrable F phase := by
    refine hgi.mono' (((Continuous.aestronglyMeasurable (by fun_prop)).mul
      hgi.ofReal.aestronglyMeasurable)) (ae_of_all _ fun z => ?_)
    simp only [F]
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (hg _ _).le]
  have hφF : fourierSlice g 0 η = ∫ z, F z ∂phase := rfl
  have hrot : ((‖fourierSlice g 0 η‖ : ℝ) : ℂ) =
      Complex.exp (-((a : ℂ) * Complex.I)) * fourierSlice g 0 η := by
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (fourierSlice g 0 η)]
    rw [mul_left_comm, ← Complex.exp_add, ← ha, neg_add_cancel, Complex.exp_zero, mul_one]
  have hl0 : lat 0 = 0 := by ext i; simp [lat]
  have hre : ∀ z : Vel × Vel, (Complex.exp (-((a : ℂ) * Complex.I)) * F z).re =
      g z.1 z.2 * Real.cos (⟪η, z.2⟫ + a) := by
    intro z
    simp only [F, hl0, inner_zero_left, mul_zero, zero_add]
    rw [← mul_assoc, ← Complex.exp_add,
      show -((a : ℂ) * Complex.I) + -(((⟪η, z.2⟫ : ℝ) : ℂ)) * Complex.I =
        ((-(⟪η, z.2⟫ + a) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]
  have hnorm : ‖fourierSlice g 0 η‖ = ∫ z, g z.1 z.2 * Real.cos (⟪η, z.2⟫ + a) ∂phase := by
    have h1 : ‖fourierSlice g 0 η‖ =
        (Complex.exp (-((a : ℂ) * Complex.I)) * fourierSlice g 0 η).re := by
      rw [← hrot, Complex.ofReal_re]
    have h2 := integral_re (𝕜 := ℂ) (hFi.const_mul (Complex.exp (-((a : ℂ) * Complex.I))))
    rw [h1, hφF, ← integral_const_mul]
    exact h2.symm.trans (integral_congr_ae (ae_of_all _ fun z => hre z))
  -- the majorant
  have hf₄ : Integrable (fun z : Vel × Vel => T.indicator (fun _ => (1 : ℝ)) z.2) phase :=
    ((integrable_indicator_iff hTm).mpr (integrableOn_const hTfin)).comp_snd _
  have hf₅ : Integrable (fun z : Vel × Vel => Real.exp (-1 - ‖z.2‖ ^ 2)) phase :=
    char_gauss_integrable.comp_snd _
  have hI₄ : ∫ z, T.indicator (fun _ => (1 : ℝ)) z.2 ∂phase = (volume T).toReal := by
    rw [integral_fun_snd, hcell, integral_indicator_const _ hTm]
    simp [Measure.real]
  have hI₅ : ∫ z, Real.exp (-1 - ‖z.2‖ ^ 2) ∂phase = G := by
    rw [integral_fun_snd (fun v : Vel => Real.exp (-1 - ‖v‖ ^ 2)), hcell, one_smul]
  obtain ⟨hΦi, hΦ⟩ := char_integral_lin hgi hEi hHi hf₄ hf₅
    (1 - δ - δ / ℓ * Real.log d) (δ / R ^ 2 + δ / ℓ) (δ / ℓ) (δ * L * d) (δ / ℓ * d)
  have hpt : ∀ z : Vel × Vel, g z.1 z.2 * Real.cos (⟪η, z.2⟫ + a) ≤
      (1 - δ - δ / ℓ * Real.log d) * g z.1 z.2 +
      (δ / R ^ 2 + δ / ℓ) * (‖z.2‖ ^ 2 * g z.1 z.2) +
      δ / ℓ * (g z.1 z.2 * Real.log (g z.1 z.2)) +
      δ * L * d * T.indicator (fun _ => (1 : ℝ)) z.2 +
      δ / ℓ * d * Real.exp (-1 - ‖z.2‖ ^ 2) := by
    intro z
    have hι : 0 ≤ T.indicator (fun _ => (1 : ℝ)) z.2 :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    have key := char_pointwise (hg z.1 z.2) hd (Real.cos_le_one (⟪η, z.2⟫ + a)) hδ0.le
      (sq_nonneg ‖z.2‖) (by linarith : (0 : ℝ) < R) (by linarith : (0 : ℝ) < ℓ) hι
      (fun hc hρ => by
        have hz : z.2 ∈ T := by
          refine ⟨hc, ?_⟩
          rw [mem_closedBall_zero_iff]
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).mp hρ
        simp [indicator_of_mem hz]) rfl
    calc _ ≤ _ := key
      _ = _ := by rw [← hL]; ring
  have hlhs : Integrable (fun z : Vel × Vel => g z.1 z.2 * Real.cos (⟪η, z.2⟫ + a)) phase :=
    (hFi.const_mul (Complex.exp (-((a : ℂ) * Complex.I)))).re.congr
      (ae_of_all _ fun z => hre z)
  have hle := integral_mono hlhs hΦi hpt
  rw [← hnorm, hΦ, hI₄, hI₅, hmass] at hle
  set I₂ := ∫ z, ‖z.2‖ ^ 2 * g z.1 z.2 ∂phase with hI₂
  set I₃ := ∫ z, g z.1 z.2 * Real.log (g z.1 z.2) ∂phase with hI₃
  set VT := (volume T).toReal with hVTdef
  have hI₂0 : 0 ≤ I₂ := integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hg _ _).le
  have hdm : 0 ≤ d * m := by positivity
  have b1 : I₂ / R ^ 2 ≤ d * m / 4 := by
    have h4 : 4 * |E| ≤ m * R := by
      rw [hR, mul_add, mul_one, mul_div_assoc', mul_comm m, mul_div_assoc, div_self hm.ne',
        mul_one]
      linarith
    have hRR : R ≤ R ^ 2 := by nlinarith only [hR1]
    rw [div_le_iff₀ (by positivity)]
    have k1 := mul_le_mul_of_nonneg_left (le_abs_self E) hd.le
    have k2 := mul_le_mul_of_nonneg_left h4 hd.le
    have k3 := mul_le_mul_of_nonneg_left hRR hdm
    linarith only [hen, k1, k2, k3]
  have b2 : L * d * VT ≤ d * m / 4 := by
    have hVT0 : 0 ≤ VT := ENNReal.toReal_nonneg
    have hL0 : 0 ≤ L := (Real.exp_pos _).le
    have h1 : 4 * L * V₀ ≤ N * m := by rw [div_le_iff₀ hm] at hNge; linarith
    have h2 := mul_le_mul_of_nonneg_left hVT (by positivity : (0 : ℝ) ≤ 4 * L)
    have h3 : (N : ℝ) * (4 * L * VT) ≤ N * m := by linarith only [h1, h2]
    have h4 : 4 * L * VT ≤ m := le_of_mul_le_mul_left h3 (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h4 hd.le
    linarith only [h5]
  have b3 : (I₃ - Real.log d * (d * m) + I₂ + d * G) / ℓ ≤ d * m / 4 := by
    have h4 : 4 * |K + E + G| ≤ m * ℓ := by
      rw [hℓ, mul_add, mul_one, mul_div_assoc', mul_comm m, mul_div_assoc, div_self hm.ne',
        mul_one]
      linarith
    rw [div_le_iff₀ (by linarith)]
    have k1 := mul_le_mul_of_nonneg_left (le_abs_self (K + E + G)) hd.le
    have k2 := mul_le_mul_of_nonneg_left h4 hd.le
    linarith only [hen, hent, k1, k2]
  calc ‖fourierSlice g 0 η‖ ≤ _ := hle
    _ = (1 - δ) * (d * m) + δ * (I₂ / R ^ 2 + L * d * VT +
        (I₃ - Real.log d * (d * m) + I₂ + d * G) / ℓ) := by ring
    _ ≤ (1 - δ) * (d * m) + δ * (3 * (d * m) / 4) := by
        have := mul_le_mul_of_nonneg_left (show I₂ / R ^ 2 + L * d * VT +
          (I₃ - Real.log d * (d * m) + I₂ + d * G) / ℓ ≤ 3 * (d * m) / 4 by
            linarith only [b1, b2, b3]) hδ0.le
        linarith only [this]
    _ = (1 - δ / 4) * (d * m) := by ring


/-- The characteristic function estimate (§5.2, [ADVW, Lemma 3]). Write
`g = ε h`; then `h` has the mass and energy of `datum 1` and, since the masses
agree, `∬ h log h ≤ ∬ datum 1 log datum 1`. A fixed velocity ball carries
at least `3/4` of the mass by the energy bound; in it the set
`cos(η·v - λ) > 1 - δ'` has volume `O(1/N)` for `δ' = 1/N²` uniformly in `λ`
and `|η| ≥ 1` (`char_volume_le`), hence mass at most `m/4` for `N` large
(split at a large value of `h`, using the entropy and
`(-h log h)₊ ≤ V²h + e^{-1-V²}`). Choosing the phase realising the modulus
gives `θ = 1 - δ'/4`. -/
theorem apriori_char_fn : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ d : ℝ, 0 < d → ∀ g : Vel → Vel → ℝ,
    (∀ x v, 0 < g x v) → Conserved d (fun _ => g) 0 →
    Integrable (fun z : Vel × Vel => g z.1 z.2 * Real.log (g z.1 z.2)) phase →
    (∫ z, g z.1 z.2 * Real.log (g z.1 z.2) ∂phase) ≤ datumEntropy d →
    ∀ η : Vel, 1 ≤ ‖η‖ → ‖fourierSlice g 0 η‖ ≤ θ * aprioriMass d := by
  obtain ⟨θ, h0, h1, H⟩ := char_core (m := aprioriMass 1)
    (E := ∫ z, ‖z.2‖ ^ 2 * datum 1 z.1 z.2 ∂phase) (K := datumEntropy 1) char_mass_pos
  refine ⟨θ, h0, h1, fun d hd g hg hc hint hent η hη => ?_⟩
  obtain ⟨⟨hmi, hmass⟩, -, ⟨hei, hen⟩⟩ := hc
  simp only [one_mul] at hmi hmass
  rw [char_mass_smul d]
  refine H d hd g hg hmi hei hint ?_ ?_ ?_ η hη
  · rw [hmass]; exact char_mass_smul d
  · exact (le_of_eq hen).trans (le_of_eq (char_energy_smul d))
  · rw [char_entropy_smul hd] at hent; linarith

end BoltzmannBlowup.Torus
