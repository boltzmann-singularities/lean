module

public import BoltzmannBlowup.Remainder.Recursion

/-!
# Uniform decay of the nonlinear gain at high velocity

The time fibre estimate and Fubini give the recurrence in `eq:remainder`
(2.8). Only the coefficient of the recursive term affects the amplitude
threshold. The errors have explicit bounds independent of time, position,
incoming velocity and γ. Theorem `IsMildFixedPoint.gain_remainder` is the
uniform estimate used for the profile (2.9).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real Topology

namespace BoltzmannBlowup

variable {k : Kernel} {f : Gas} {d R δ : ℝ} {v : Vel}

/-- Integrating the pointwise gain estimate along the line recovers
the three errors and the linear term in the tail supremum. -/
theorem IsMildFixedPoint.nonlinear_fibre_le (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hR : 0 < R) (hv : R ≤ bracket v) (hδ : 0 < δ) (hu : δ < 1/4)
    (t : ℝ) (x : Vel) (p : CollisionSpace) (hp : p.1 ≠ v) :
    (∫ s in Icc 0 t, nonlinearLineGain k f t x v (p,s)) ≤
      2 * d * gainTail k f (R / √2) * (∫ s in Icc 0 t, lineGain k t x v (p,s)) +
      2 * d ^ 2 * (envelope k t x v * √π * remainderWeight k v R δ p) := by
  obtain ⟨z, y, h⟩ := exists_fastPair v p
  have he := fast_fibre_estimate k t x hR hv hδ hu hp h
  have hi := (lineGain_integrableOn k t x v p).integrable
  have hj : IntegrableOn
      (fun s => concentration k s (flight t s x v) z * lineGain k t x v (p,s)) (Icc 0 t) := by
    have hm : Measurable (fun s => concentration k s (flight t s x v) z) := by
      unfold concentration focusY flight
      fun_prop
    refine hi.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (Eventually.of_forall fun s => ?_)
    have hn := lineGain_nonneg k t s x v p
    have hc := concentration_mem k s (flight t s x v) z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.1 hn)]
    exact mul_le_of_le_one_left hn hc.2
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity)))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    (hi.const_mul _) (hj.integrable.const_mul _)]
  exact setIntegral_mono_of_nonneg
    (fun s _ => hf.1.nonlinearLineGain_nonneg _ _ _ _)
    (fun s hs => hf.outgoing_estimate hd hs.1 hv h t x)
    ((hi.const_mul _).add (hj.integrable.const_mul _))

/-- Put the velocity and angular integrations back after the time
integration. This is where the restricted angular estimate is used. -/
theorem IsMildFixedPoint.integratedGain_recursion (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hR : 2 ≤ R) (hv : R ≤ bracket v) (hδ : 0 < δ) (hu : δ < 1/4)
    (t : ℝ) (x : Vel) :
    integratedGain k f t x v ≤
      2 * d * gainTail k f (R / √2) * (4096 * envelope k t x v) +
      2 * d ^ 2 * (envelope k t x v * √π *
        (320 * δ ^ 2 + 65536 / (δ * R) + 8192 / (δ * radialWidth k (R / √2)))) := by
  have hI := hf.1.nonlinearLineGain_integrable t x v
  obtain ⟨hi, -, hb⟩ := envelope_gain_on_line_on t k t x v
  obtain ⟨hj, he⟩ := remainder_weight_integral k hR hv hδ hu
  have hpos := hf.gainTail_nonneg (R / √2)
  have hw := envelope_pos k t x v
  have hr : 0 < R := by linarith only [hR]
  let A := 2 * d * gainTail k f (R / √2)
  let B := 2 * d ^ 2
  let W := envelope k t x v * √π
  have hi' := hi.integral_prod_left.const_mul A
  have hj' := (hj.const_mul W).const_mul B
  refine (hf.1.integratedGain_le_on t le_rfl x v).trans ?_
  change (∫ s in Icc 0 t, ∫ p, nonlinearLineGain k f t x v (p,s) ∂collisionMeasure) ≤ _
  rw [← integral_prod_symm _ hI, integral_prod _ hI]
  refine (integral_mono_ae hI.integral_prod_left (hi'.add hj')
    ((collision_ae_ne v).mono fun p hp =>
      hf.nonlinear_fibre_le hd hr hv hδ hu t x p hp)).trans ?_
  simp only [Pi.add_apply, integral_add hi' hj', integral_const_mul]
  have hb' : (∫ p, (∫ s in Icc 0 t, lineGain k t x v (p,s)) ∂collisionMeasure) ≤
      4096 * envelope k t x v := by
    rw [← integral_prod _ hi, integral_prod_symm _ hi]
    exact hb
  exact add_le_add (mul_le_mul_of_nonneg_left hb' (by unfold A; positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by unfold W; positivity))
      (by unfold B; positivity))

private theorem error_arithmetic {D W H : ℝ} (hD : 0 < D) (hW : 0 < W)
    (hδ : 0 < δ) (hR : 0 < R) (d : ℝ) :
    2 * d * H * (4096 * W) + 2 * d ^ 2 * (W * √π *
      (320 * δ ^ 2 + 65536 / (δ * R) + 8192 / (δ * D))) ≤
      (8192 * d * H + 262144 * d ^ 2 * δ ^ 2 +
        262144 * d ^ 2 / (δ * R) + 262144 * d ^ 2 / (δ * D)) * W := by
  have h := mul_le_mul_of_nonneg_left SmallData.gaussian_factor.2 hW.le
  have hm := mul_le_mul_of_nonneg_right h
    (show 0 ≤ 320 * δ ^ 2 + 65536 / (δ * R) + 8192 / (δ * D) by positivity)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm
    (by positivity : (0:ℝ) ≤ 2 * d ^ 2))).trans ?_
  rw [show 2 * d * H * (4096 * W) + 2 * d ^ 2 * (W * 2 *
        (320 * δ ^ 2 + 65536 / (δ * R) + 8192 / (δ * D))) =
      (8192 * d * H + 1280 * d ^ 2 * δ ^ 2 +
        262144 * d ^ 2 / (δ * R) + 32768 * d ^ 2 / (δ * D)) * W by ring]
  gcongr <;> norm_num

/-- The numerical constants in the full recurrence. Only 8192, from
twice the line estimate, is involved in the absorption. -/
theorem IsMildFixedPoint.gainTail_recursion (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) :
    GainRecursion (gainTail k f) (fun R => radialWidth k (R / √2)) 8192 262144 d := by
  intro δ hδ hu
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
  have hr : 0 < R := by linarith only [hR]
  have hD := fast_width_pos k hr
  apply csSup_le (gainTailValues_nonempty k f R)
  rintro a (rfl | ⟨t, _, x, v, hv, rfl⟩)
  · have hh := hf.gainTail_nonneg (R / √2)
    positivity
  apply (div_le_iff₀ (envelope_pos _ _ _ _)).mpr
  exact (hf.integratedGain_recursion hd hR hv hδ hu t x).trans
    (error_arithmetic hD (envelope_pos _ _ _ _) hδ hr d)

/-- Decay of the supremum H defined in (2.8). -/
theorem IsMildFixedPoint.gainTail_tendsto (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) :
    Tendsto (gainTail k f) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ => R / √2) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  refine remainder_tendsto hf.gainTail_antitone hf.gainTail_nonneg
    ((radialWidth_atTop k).comp h) ?_ (hf.gainTail_recursion hd)
  have hh := SmallData.threshold_smallness hs
  unfold SmallData.lineConstant at hh
  linarith only [hh]

/-- Uniform negligible gain over the full time half-line.
This proves (2.8) for the actual solution. -/
theorem IsMildFixedPoint.gain_remainder (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ t ∈ Ici (0 : ℝ), ∀ x v : Vel,
      R ≤ bracket v → |integratedGain k f t x v| ≤ ε * envelope k t x v := by
  intro ε hε
  filter_upwards [(hf.gainTail_tendsto hd hs).eventually (gt_mem_nhds hε)] with R hR
  intro t ht x v hv
  rw [abs_of_nonneg (hf.1.integratedGain_nonneg t x v)]
  exact (hf.integratedGain_le_tail ht x v hv).trans
    (mul_le_mul_of_nonneg_right hR.le (envelope_pos _ _ _ _).le)

end BoltzmannBlowup
