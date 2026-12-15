module

public import BoltzmannBlowup.Torus.Construction.Iteration
public import BoltzmannBlowup.Mild.Equation

/-!
# The integrated equation on every characteristic

The last step of §2.4. Variation of constants turns the fixed point of the
positive map `eq:map` (2.7) into the integrated form of `eq:boltz` (1.1) on
every free line, with the gain and the loss separately integrable in time,
also through the focusing time.

The proof is the whole-space argument of `BoltzmannBlowup/Mild/Equation.lean`
(`scalar_mild_equation`), with the line integrability of the gain and of the
density supplied by `LineWeight.gain_line` and `LineWeight.density_line`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup.Torus

variable {ω : Gas} {R : ℝ} {f : Gas}

/-- Pointwise bound of the gain integrand of a density dominated by `R ω`. -/
private theorem gainTerm_enorm_le (hω0 : ∀ t x v, 0 < ω t x v) (hR : 0 ≤ R)
    (hf : ∀ t x v, 0 ≤ f t x v ∧ f t x v ≤ R * ω t x v) (s : ℝ) (y v : Vel)
    (p : CollisionSpace) :
    ‖gainTerm κ (f s y) (f s y) v p‖ₑ ≤ ENNReal.ofReal (R * R) *
      ENNReal.ofReal (ω s y (postV v p.1 p.2.val) * ω s y (postW v p.1 p.2.val)) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (mul_nonneg hR hR), gainTerm_kappa]
  have h₁ := hf s y (postV v p.1 p.2.val)
  have h₂ := hf s y (postW v p.1 p.2.val)
  rw [abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul h₁.2 h₂.2 h₂.1
    (mul_nonneg hR (hω0 _ _ _).le)).trans_eq (by ring))

/-- Pointwise bound of a density dominated by `R ω`. -/
private theorem density_enorm_le (hR : 0 ≤ R)
    (hf : ∀ t x v, 0 ≤ f t x v ∧ f t x v ≤ R * ω t x v) (s : ℝ) (y w : Vel) :
    ‖f s y w‖ₑ ≤ ENNReal.ofReal R * ENNReal.ofReal (ω s y w) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hR, abs_of_nonneg (hf s y w).1]
  exact ENNReal.ofReal_le_ofReal (hf s y w).2

private theorem slice_measurable (hf : BorelGas f) (s : ℝ) (y : Vel) : Measurable (f s y) :=
  hf.comp (show Measurable (fun w : Vel => (s, y, w)) by fun_prop)

private theorem gainTerm_slice_measurable (hf : BorelGas f) (s : ℝ) (y v : Vel) :
    Measurable (gainTerm κ (f s y) (f s y) v) := by
  have hs := slice_measurable hf s y
  rw [show gainTerm κ (f s y) (f s y) v = fun p : CollisionSpace =>
      f s y (postV v p.1 p.2.val) * f s y (postW v p.1 p.2.val) from
    funext (gainTerm_kappa _ _ v)]
  exact (hs.comp (show Measurable fun p : CollisionSpace => postV v p.1 p.2.val by
    unfold postV; fun_prop)).mul (hs.comp (show Measurable fun p : CollisionSpace =>
      postW v p.1 p.2.val by unfold postW; fun_prop))

private theorem line_density_measurable (hω : BorelGas ω) (y v : Vel) :
    Measurable (fun s => ∫⁻ w, ENNReal.ofReal (ω s (y + s • v) w)) :=
  Measurable.lintegral_prod_right'
    (f := fun q : ℝ × Vel => ENNReal.ofReal (ω q.1 (y + q.1 • v) q.2))
    (ENNReal.measurable_ofReal.comp (hω.comp
      (show Measurable fun q : ℝ × Vel => (q.1, y + q.1 • v, q.2) by fun_prop)))

private theorem line_gainWeight_measurable (hω : BorelGas ω) (y v : Vel) :
    Measurable (fun s => ∫⁻ p, ENNReal.ofReal (ω s (y + s • v) (postV v p.1 p.2.val) *
      ω s (y + s • v) (postW v p.1 p.2.val)) ∂collisionMeasure) :=
  Measurable.lintegral_prod_right'
    (f := fun q : ℝ × CollisionSpace => ENNReal.ofReal
      (ω q.1 (y + q.1 • v) (postV v q.2.1 q.2.2.val) *
        ω q.1 (y + q.1 • v) (postW v q.2.1 q.2.2.val)))
    (ENNReal.measurable_ofReal.comp ((hω.comp
      (show Measurable fun q : ℝ × CollisionSpace =>
        (q.1, y + q.1 • v, postV v q.2.1 q.2.2.val) by
          unfold postV; fun_prop)).mul (hω.comp
      (show Measurable fun q : ℝ × CollisionSpace =>
        (q.1, y + q.1 • v, postW v q.2.1 q.2.2.val) by
          unfold postW; fun_prop))))

/-- The integrated equation (mild form) on every characteristic of `[0,2]`
for a fixed point of `slabMap a` in the weighted ball. -/
theorem slab_mild_line {ω : Gas} {π : Vel → ℝ} {Cρ Cg d : ℝ}
    (hω : LineWeight ω π Cρ Cg) {a : Vel → Vel → ℝ}
    (ha : Continuous (fun z : Vel × Vel => a z.1 z.2))
    (hab : ∀ x v, 0 ≤ a x v ∧ a x v ≤ d * ω 0 x v) (hd : 0 < d)
    {f : Gas} (hb : BorelGas f) (hfix : slabMap a f = f)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v ∧ f t x v ≤ 2 * d * ω t x v)
    (y v : Vel) :
    (∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 2),
      Integrable (gainTerm κ (f s (y + s • v)) (f s (y + s • v)) v) collisionMeasure ∧
      Integrable (fun w : Vel => f s (y + s • v) w)) ∧
    IntegrableOn (fun s => gain κ f f s (y + s • v) v) (Icc 0 2) ∧
    IntegrableOn (fun s => f s (y + s • v) v * loss κ f s (y + s • v) v) (Icc 0 2) ∧
    ∀ t ∈ Icc (0 : ℝ) 2, f t (y + t • v) v =
      a y v + ∫ s in Icc 0 t, collisionRhs κ f s (y + s • v) v := by
  -- continuity and the bounds of the datum are not needed: only the fixed-point identity is
  have _ := ha
  have _ := hab
  set R : ℝ := 2 * d with hRdef
  have hR : 0 ≤ R := by positivity
  have hfix' (t : ℝ) (x w : Vel) : slabMap a f t x w = f t x w := by rw [hfix]
  -- the fixed point lies in the ball of radius `2d` at all times
  have hball : ∀ t x w, 0 ≤ f t x w ∧ f t x w ≤ R * ω t x w := by
    intro t x w
    by_cases ht : t ∈ Icc (0 : ℝ) 2
    · exact hbd t ht x w
    · rw [← hfix' t x w, slabMap_out a f ht x w]
      exact ⟨le_rfl, mul_nonneg hR (hω.pos t x w).le⟩
  -- line estimates of the weight on the characteristic through `y`
  have hdens (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      ∫⁻ s in Icc 0 t, ∫⁻ w, ENNReal.ofReal (ω s (y + s • v) w) ≤ ENNReal.ofReal Cρ := by
    simpa only [flight_characteristic] using hω.density_line t ht (y + t • v) v
  have hgw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      ∫⁻ s in Icc 0 t, ∫⁻ p, ENNReal.ofReal (ω s (y + s • v) (postV v p.1 p.2.val) *
        ω s (y + s • v) (postW v p.1 p.2.val)) ∂collisionMeasure ≤
        ENNReal.ofReal (Cg * π v) := by
    simpa only [flight_characteristic] using hω.gain_line t ht (y + t • v) v
  have hline : Measurable fun s : ℝ => (s, y + s • v, v) := by fun_prop
  -- integrability of the gain on `[0,t]`
  have hgain (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      IntegrableOn (fun s => gain κ f f s (y + s • v) v) (Icc 0 t) := by
    refine ⟨((gain_measurable κ hb hb).comp hline).aestronglyMeasurable, ?_⟩
    change ∫⁻ s in Icc 0 t, ‖gain κ f f s (y + s • v) v‖ₑ < ⊤
    calc ∫⁻ s in Icc 0 t, ‖gain κ f f s (y + s • v) v‖ₑ
        ≤ ∫⁻ s in Icc 0 t, ENNReal.ofReal (R * R) * ∫⁻ p, ENNReal.ofReal
            (ω s (y + s • v) (postV v p.1 p.2.val) * ω s (y + s • v) (postW v p.1 p.2.val))
            ∂collisionMeasure := by
          refine lintegral_mono fun s => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_mono fun p => gainTerm_enorm_le hω.pos hR hball s _ v p)
      _ = ENNReal.ofReal (R * R) * ∫⁻ s in Icc 0 t, ∫⁻ p, ENNReal.ofReal
            (ω s (y + s • v) (postV v p.1 p.2.val) * ω s (y + s • v) (postW v p.1 p.2.val))
            ∂collisionMeasure := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((hgw t ht).trans_lt ENNReal.ofReal_lt_top)
  -- integrability of the loss frequency on `[0,t]`
  have hloss (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      IntegrableOn (fun s => loss κ f s (y + s • v) v) (Icc 0 t) := by
    refine ⟨((loss_measurable κ hb).comp hline).aestronglyMeasurable, ?_⟩
    change ∫⁻ s in Icc 0 t, ‖loss κ f s (y + s • v) v‖ₑ < ⊤
    calc ∫⁻ s in Icc 0 t, ‖loss κ f s (y + s • v) v‖ₑ
        ≤ ∫⁻ s in Icc 0 t, ENNReal.ofReal R * ∫⁻ w, ENNReal.ofReal (ω s (y + s • v) w) := by
          refine lintegral_mono fun s => ?_
          rw [loss_kappa, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_mono fun w => density_enorm_le hR hball s _ w)
      _ = ENNReal.ofReal R * ∫⁻ s in Icc 0 t, ∫⁻ w, ENNReal.ofReal (ω s (y + s • v) w) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((hdens t ht).trans_lt ENNReal.ofReal_lt_top)
  have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  refine ⟨?_, hgain 2 h2, ?_, ?_⟩
  · -- the velocity integrals exist at almost every time
    have hfd := ae_lt_top (line_density_measurable hω.borel y v)
      ((hdens 2 h2).trans_lt ENNReal.ofReal_lt_top).ne
    have hfg := ae_lt_top (line_gainWeight_measurable hω.borel y v)
      ((hgw 2 h2).trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [hfd, hfg] with s hs₁ hs₂
    refine ⟨⟨(gainTerm_slice_measurable hb s _ v).aestronglyMeasurable, ?_⟩,
      ⟨(slice_measurable hb s _).aestronglyMeasurable, ?_⟩⟩
    · change ∫⁻ p, ‖gainTerm κ (f s (y + s • v)) (f s (y + s • v)) v p‖ₑ ∂collisionMeasure < ⊤
      refine (lintegral_mono fun p => gainTerm_enorm_le hω.pos hR hball s _ v p).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs₂
    · change ∫⁻ w, ‖f s (y + s • v) w‖ₑ < ⊤
      refine (lintegral_mono fun w => density_enorm_le hR hball s _ w).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs₁
  · -- the full loss: the density is bounded on the line by the transported weight
    refine (hloss 2 h2).bdd_mul (c := R * ω 0 y v)
      ((hb.comp hline).aestronglyMeasurable) (Filter.Eventually.of_forall fun s => ?_)
    have htr := hω.transported 0 s (y + (0 : ℝ) • v) v
    rw [flight_characteristic, zero_smul, add_zero] at htr
    rw [Real.norm_eq_abs, abs_of_nonneg (hball s _ v).1, ← htr]
    exact (hball s _ v).2
  · -- variation of constants on the characteristic
    intro t ht
    have he : ∀ s ∈ Icc 0 t, f s (y + s • v) v =
        Real.exp (-(∫ r in Icc 0 s, loss κ f r (y + r • v) v)) * a y v +
        ∫ u in Icc 0 s, Real.exp (-(∫ r in Icc u s, loss κ f r (y + r • v) v)) *
          gain κ f f u (y + u • v) v := by
      intro s hs
      have hs2 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans ht.2⟩
      rw [← hfix' s, slabMap_eq a f hs2]
      simp only [attenuation, integratedGain, flight_characteristic, add_sub_cancel_right]
    exact (scalar_mild_equation ht.1 (hloss t ht) (hgain t ht) he).2

end BoltzmannBlowup.Torus
