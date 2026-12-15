module

public import BoltzmannBlowup.Torus.Construction.Slab

/-!
# The signed iteration on the slab (`eq:signed`)

The undamped iteration (`eq:signed`)
`g⁰ = 0, g^{n+1} = f_in(X₀, v) + ∫₀ᵗ Q(gⁿ,gⁿ)(u, X_u, v) du`
is run on the slab `[0,2]` in the signed ball of radius `2d` for the
weight `W`. The line estimates of the weight make it a contraction with
factor `1/2`, and the slab solution `slabSol d` is a fixed point by the
integrated equation on every characteristic. Hence the signed iterates
converge to the slab solution in the weighted supremum norm
(`signedIter_gap`, `signedIter_tendsto`). This is the iteration
differentiated in §3.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The signed map (`eq:signed`) on the slab `[0,2]`, extended by zero. -/
def signedSlabMap (d : ℝ) (g : Gas) : Gas := fun t x v =>
  if t ∈ Icc (0 : ℝ) 2 then
    free d t x v + ∫ s in Icc 0 t, collisionRhs κ g s (flight t s x v) v
  else 0

/-- The signed iterates (`eq:signed`), starting from zero. -/
def signedIter (d : ℝ) (n : ℕ) : Gas := picard (signedSlabMap d) n

/-- Signed Borel densities bounded by `R` times the weight `ω`. -/
def SBall (ω : Gas) (R : ℝ) (f : Gas) : Prop :=
  BorelGas f ∧ ∀ t x v, |f t x v| ≤ R * ω t x v

variable {ω : Gas} {π : Vel → ℝ} {Cρ Cg R D : ℝ} {f g : Gas}

private theorem abs_integral_le_of_lintegral' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hb : ∫⁻ a, ‖h a‖ₑ ∂μ ≤ ENNReal.ofReal C) :
    |∫ a, h a ∂μ| ≤ C := by
  have h' := (eNorm_integral_le_lintegral_eNorm h).trans hb
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hC] at h'

private theorem integrable_of_lintegral_ofReal' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hm : Measurable h) (hn : ∀ a, 0 ≤ h a)
    (hb : ∫⁻ a, ENNReal.ofReal (h a) ∂μ < ⊤) : Integrable h μ := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change ∫⁻ a, ‖h a‖ₑ ∂μ < ⊤
  simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hn _)]
  exact hb

/-- The collision term of the zero density vanishes. -/
theorem collisionRhs_zero (s : ℝ) (y v : Vel) : collisionRhs κ 0 s y v = 0 := by
  simp [collisionRhs, gain, gainTerm]

/-- The zero density lies in every signed ball of non-negative radius. -/
theorem SBall.zero (hω0 : ∀ t x v, 0 < ω t x v) (hR : 0 ≤ R) : SBall ω R 0 :=
  ⟨measurable_const, fun t x v => by
    simp only [Pi.zero_apply, abs_zero]; exact mul_nonneg hR (hω0 t x v).le⟩

/-- A signed density in the ball has weighted gap `R` to zero. -/
private theorem SBall.gap_zero (hf : SBall ω R f) : WGap ω R f 0 := fun t x v => by
  simpa using hf.2 t x v

private theorem SBall.slice (hf : SBall ω R f) (s : ℝ) (y : Vel) : Measurable (f s y) :=
  hf.1.comp (show Measurable (fun w : Vel => (s, y, w)) by fun_prop)

/-- The difference of the collision terms on one slice where the weight has
finite density and finite gain. -/
private theorem rhs_diff_enorm (hω : BorelGas ω) (hω0 : ∀ t x v, 0 < ω t x v)
    (hf : SBall ω R f) (hg : SBall ω R g) (hR : 0 ≤ R) (hgap : WGap ω D f g) (hD : 0 ≤ D)
    (s : ℝ) (y v : Vel) (hfinρ : ∫⁻ w, ENNReal.ofReal (ω s y w) < ⊤)
    (hfinG : slabGainWeight ω s y v < ⊤) :
    ‖collisionRhs κ f s y v - collisionRhs κ g s y v‖ₑ ≤
      ENNReal.ofReal (2 * R * D) * (slabGainWeight ω s y v +
        ENNReal.ofReal (ω s y v) * ∫⁻ w, ENNReal.ofReal (ω s y w)) := by
  -- the gain part
  let Ω := fun p : CollisionSpace => ω s y (postV v p.1 p.2.val) * ω s y (postW v p.1 p.2.val)
  have hΩm : Measurable Ω :=
    (hω.comp (show Measurable (fun p : CollisionSpace => (s, y, postV v p.1 p.2.val)) by
      unfold postV; fun_prop)).mul
    (hω.comp (show Measurable (fun p : CollisionSpace => (s, y, postW v p.1 p.2.val)) by
      unfold postW; fun_prop))
  have hΩi : Integrable Ω collisionMeasure := integrable_of_lintegral_ofReal' hΩm
    (fun p => mul_nonneg (hω0 _ _ _).le (hω0 _ _ _).le) hfinG
  have hi (F : Gas) (hF : SBall ω R F) :
      Integrable (gainTerm κ (F s y) (F s y) v) collisionMeasure := by
    refine (hΩi.const_mul (R * R)).mono' ((gainTerm_measurable κ hF.1 hF.1).comp
      (show Measurable (fun z : CollisionSpace => ((s, y, v), z)) by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, gainTerm_kappa, abs_mul]
    have h₁ := hF.2 s y (postV v p.1 p.2.val)
    have h₂ := hF.2 s y (postW v p.1 p.2.val)
    exact (mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg hR (hω0 _ _ _).le)).trans_eq (by ring)
  have hG : ‖gain κ f f s y v - gain κ g g s y v‖ₑ ≤
      ENNReal.ofReal (2 * R * D) * slabGainWeight ω s y v := by
    unfold gain
    rw [← integral_sub (hi f hf) (hi g hg), slabGainWeight,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun p => ?_)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gainTerm_kappa]
    have h₂ := hf.2 s y (postW v p.1 p.2.val)
    have h₃ := hg.2 s y (postV v p.1 p.2.val)
    have d₁ := hgap s y (postV v p.1 p.2.val)
    have d₂ := hgap s y (postW v p.1 p.2.val)
    have hw₁ := (hω0 s y (postV v p.1 p.2.val)).le
    have hw₂ := (hω0 s y (postW v p.1 p.2.val)).le
    calc _ = |(f s y (postV v p.1 p.2.val) - g s y (postV v p.1 p.2.val)) *
            f s y (postW v p.1 p.2.val) +
          g s y (postV v p.1 p.2.val) *
            (f s y (postW v p.1 p.2.val) - g s y (postW v p.1 p.2.val))| := by ring_nf
      _ ≤ |f s y (postV v p.1 p.2.val) - g s y (postV v p.1 p.2.val)| *
            |f s y (postW v p.1 p.2.val)| +
          |g s y (postV v p.1 p.2.val)| *
            |f s y (postW v p.1 p.2.val) - g s y (postW v p.1 p.2.val)| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul]
      _ ≤ (D * ω s y (postV v p.1 p.2.val)) * (R * ω s y (postW v p.1 p.2.val)) +
          (R * ω s y (postV v p.1 p.2.val)) * (D * ω s y (postW v p.1 p.2.val)) :=
        add_le_add (mul_le_mul d₁ h₂ (abs_nonneg _) (by positivity))
          (mul_le_mul h₃ d₂ (abs_nonneg _) (by positivity))
      _ = _ := by ring
  -- the loss part
  have hωi : Integrable (ω s y) := integrable_of_lintegral_ofReal'
    (hω.comp (show Measurable (fun w : Vel => (s, y, w)) by fun_prop)) (fun w => (hω0 s y w).le)
    hfinρ
  have hFi (F : Gas) (hF : SBall ω R F) : Integrable (F s y) :=
    (hωi.const_mul R).mono' (hF.slice s y).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hF.2 s y w)
  set I := ∫ w, ω s y w with hI
  have hI0 : 0 ≤ I := integral_nonneg fun w => (hω0 s y w).le
  have hIe : ENNReal.ofReal I = ∫⁻ w, ENNReal.ofReal (ω s y w) :=
    ofReal_integral_eq_lintegral_ofReal hωi (Eventually.of_forall fun w => (hω0 s y w).le)
  have hlf : |loss κ f s y v| ≤ R * I := by
    rw [loss_kappa, hI, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hFi f hf).abs
      (hωi.const_mul R) fun w => hf.2 s y w)
  have hld : |loss κ f s y v - loss κ g s y v| ≤ D * I := by
    rw [loss_kappa, loss_kappa, ← integral_sub (hFi f hf) (hFi g hg), hI, ← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans (integral_mono ((hFi f hf).sub (hFi g hg)).abs
      (hωi.const_mul D) fun w => hgap s y w)
  have hL : |f s y v * loss κ f s y v - g s y v * loss κ g s y v| ≤
      2 * R * D * (ω s y v * I) := by
    have hw := (hω0 s y v).le
    calc _ = |(f s y v - g s y v) * loss κ f s y v +
          g s y v * (loss κ f s y v - loss κ g s y v)| := by ring_nf
      _ ≤ |f s y v - g s y v| * |loss κ f s y v| +
          |g s y v| * |loss κ f s y v - loss κ g s y v| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (D * ω s y v) * (R * I) + (R * ω s y v) * (D * I) :=
        add_le_add (mul_le_mul (hgap s y v) hlf (abs_nonneg _) (by positivity))
          (mul_le_mul (hg.2 s y v) hld (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hLe : ‖f s y v * loss κ f s y v - g s y v * loss κ g s y v‖ₑ ≤
      ENNReal.ofReal (2 * R * D) *
        (ENNReal.ofReal (ω s y v) * ∫⁻ w, ENNReal.ofReal (ω s y w)) := by
    rw [Real.eNorm_eq_ofReal_abs, ← hIe, ← ENNReal.ofReal_mul (hω0 s y v).le,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hL
  have he : collisionRhs κ f s y v - collisionRhs κ g s y v =
      (gain κ f f s y v - gain κ g g s y v) -
        (f s y v * loss κ f s y v - g s y v * loss κ g s y v) := by
    simp only [collisionRhs]; ring
  rw [he, mul_add]
  exact (eNorm_sub_le).trans (add_le_add hG hLe)

private theorem lineDensity_measurable' (hω : BorelGas ω) (t : ℝ) (x v : Vel) :
    Measurable (fun s => ∫⁻ w, ENNReal.ofReal (ω s (flight t s x v) w)) :=
  Measurable.lintegral_prod_right'
    (f := fun q : ℝ × Vel => ENNReal.ofReal (ω q.1 (flight t q.1 x v) q.2))
    (ENNReal.measurable_ofReal.comp (hω.comp
      (show Measurable fun q : ℝ × Vel => (q.1, flight t q.1 x v, q.2) by unfold flight; fun_prop)))

private theorem lineGainWeight_measurable' (hω : BorelGas ω) (t : ℝ) (x v : Vel) :
    Measurable (fun s => slabGainWeight ω s (flight t s x v) v) :=
  Measurable.lintegral_prod_right'
    (f := fun q : ℝ × CollisionSpace => ENNReal.ofReal
      (ω q.1 (flight t q.1 x v) (postV v q.2.1 q.2.2.val) *
        ω q.1 (flight t q.1 x v) (postW v q.2.1 q.2.2.val)))
    (ENNReal.measurable_ofReal.comp ((hω.comp
      (show Measurable fun q : ℝ × CollisionSpace =>
        (q.1, flight t q.1 x v, postV v q.2.1 q.2.2.val) by
          unfold flight postV; fun_prop)).mul (hω.comp
      (show Measurable fun q : ℝ × CollisionSpace =>
        (q.1, flight t q.1 x v, postW v q.2.1 q.2.2.val) by
          unfold flight postW; fun_prop))))

/-- Joint measurability of the collision term. -/
theorem collisionRhs_measurable (hf : BorelGas f) :
    Measurable (fun z : ℝ × Vel × Vel => collisionRhs κ f z.1 z.2.1 z.2.2) := by
  have h := (BoltzmannBlowup.gain_measurable κ hf hf).sub (hf.mul (loss_measurable κ hf))
  exact h

private theorem lineRhs_measurable (hf : BorelGas f) (t : ℝ) (x v : Vel) :
    Measurable (fun s => collisionRhs κ f s (flight t s x v) v) := by
  have hp : Measurable fun s : ℝ => (s, flight t s x v, v) := by unfold flight; fun_prop
  have hm := (collisionRhs_measurable hf).comp hp
  simp only [Function.comp_def] at hm
  exact hm

/-- The difference of the collision terms along a line of the slab. -/
private theorem SBall.line_diff (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ) (hCg : 0 ≤ Cg)
    (hf : SBall ω R f) (hg : SBall ω R g)
    (hR : 0 ≤ R) (hgap : WGap ω D f g) (hD : 0 ≤ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (x v : Vel) :
    ∫⁻ s in Icc 0 t, ‖collisionRhs κ f s (flight t s x v) v -
        collisionRhs κ g s (flight t s x v) v‖ₑ ≤
      ENNReal.ofReal (2 * R * D * (Cg * π v + Cρ * ω t x v)) := by
  have hπ := (hω.majorant t x v).1
  have hw := (hω.pos t x v).le
  have hfinρ : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ∫⁻ w, ENNReal.ofReal (ω s (flight t s x v) w) < ⊤ :=
    ae_lt_top' (lineDensity_measurable' hω.borel t x v).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hω.density_line t ht x v))
  have hfinG : ∀ᵐ s ∂volume.restrict (Icc 0 t), slabGainWeight ω s (flight t s x v) v < ⊤ :=
    ae_lt_top' (lineGainWeight_measurable' hω.borel t x v).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hω.gain_line t ht x v))
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ‖collisionRhs κ f s (flight t s x v) v - collisionRhs κ g s (flight t s x v) v‖ₑ ≤
        ENNReal.ofReal (2 * R * D) * (slabGainWeight ω s (flight t s x v) v +
          ENNReal.ofReal (ω t x v) * ∫⁻ w, ENNReal.ofReal (ω s (flight t s x v) w)) := by
    filter_upwards [hfinρ, hfinG] with s h1 h2
    have h := rhs_diff_enorm hω.borel hω.pos hf hg hR hgap hD s (flight t s x v) v h1 h2
    rwa [hω.transported t s x v] at h
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (lineGainWeight_measurable' hω.borel t x v),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (2 * R * D) * ((∫⁻ s in Icc 0 t, slabGainWeight ω s (flight t s x v) v) +
        ENNReal.ofReal (ω t x v) *
          ∫⁻ s in Icc 0 t, ∫⁻ w, ENNReal.ofReal (ω s (flight t s x v) w))
      ≤ ENNReal.ofReal (2 * R * D) * (ENNReal.ofReal (Cg * π v) +
        ENNReal.ofReal (ω t x v) * ENNReal.ofReal Cρ) := by
        gcongr
        · exact hω.gain_line t ht x v
        · exact hω.density_line t ht x v
    _ = _ := by
      rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

/-- The collision term of a density in the signed ball along a line of the slab. -/
private theorem SBall.line_enorm (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ) (hCg : 0 ≤ Cg)
    (hf : SBall ω R f) (hR : 0 ≤ R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    ∫⁻ s in Icc 0 t, ‖collisionRhs κ f s (flight t s x v) v‖ₑ ≤
      ENNReal.ofReal (2 * R * R * (Cg * π v + Cρ * ω t x v)) := by
  have h := hf.line_diff hω hCρ hCg (SBall.zero hω.pos hR) hR hf.gap_zero hR ht x v
  simpa only [collisionRhs_zero, sub_zero] using h

/-- The collision term is integrable along every line of the slab. -/
theorem SBall.line_integrable (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ) (hCg : 0 ≤ Cg)
    (hf : SBall ω R f) (hR : 0 ≤ R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    IntegrableOn (fun s => collisionRhs κ f s (flight t s x v) v) (Icc 0 t) :=
  ⟨(lineRhs_measurable hf.1 t x v).aestronglyMeasurable,
    (hf.line_enorm hω hCρ hCg hR ht x v).trans_lt ENNReal.ofReal_lt_top⟩

/-- Lipschitz bound for the integrated collision term. -/
theorem SBall.integral_diff (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ) (hCg : 0 ≤ Cg)
    (hf : SBall ω R f) (hg : SBall ω R g)
    (hR : 0 ≤ R) (hgap : WGap ω D f g) (hD : 0 ≤ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (x v : Vel) :
    |(∫ s in Icc 0 t, collisionRhs κ f s (flight t s x v) v) -
        ∫ s in Icc 0 t, collisionRhs κ g s (flight t s x v) v| ≤
      2 * R * D * (Cg * π v + Cρ * ω t x v) := by
  have hπ := (hω.majorant t x v).1
  have hw := (hω.pos t x v).le
  rw [← integral_sub (hf.line_integrable hω hCρ hCg hR ht x v)
    (hg.line_integrable hω hCρ hCg hR ht x v)]
  exact abs_integral_le_of_lintegral' (by positivity) (hf.line_diff hω hCρ hCg hg hR hgap hD ht x v)

/-- Bound for the integrated collision term. -/
theorem SBall.integral_le (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ) (hCg : 0 ≤ Cg)
    (hf : SBall ω R f) (hR : 0 ≤ R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    |∫ s in Icc 0 t, collisionRhs κ f s (flight t s x v) v| ≤
      2 * R * R * (Cg * π v + Cρ * ω t x v) := by
  have hπ := (hω.majorant t x v).1
  have hw := (hω.pos t x v).le
  exact abs_integral_le_of_lintegral' (by positivity) (hf.line_enorm hω hCρ hCg hR ht x v)

/-! ### The signed map with the weight `W` -/

/-- Free transport of the periodic datum is jointly continuous. -/
private theorem free_continuous (d : ℝ) :
    Continuous (fun z : ℝ × Vel × Vel => free d z.1 z.2.1 z.2.2) :=
  (datum_continuous d).comp (show Continuous (fun z : ℝ × Vel × Vel =>
    (z.2.1 - z.1 • z.2.2, z.2.2)) by fun_prop)

/-- The signed map preserves joint Borel measurability. -/
private theorem signedSlabMap_measurable (d : ℝ) (hf : BorelGas f) : BorelGas (signedSlabMap d f) := by
  have hm := (collisionRhs_measurable hf).comp
    (show Measurable (fun z : (ℝ × Vel × Vel) × ℝ =>
      (z.2, flight z.1.1 z.2 z.1.2.1 z.1.2.2, z.1.2.2)) by unfold flight; fun_prop)
  have hj := measurable_interval_integral hm
    (show Measurable (fun _ : ℝ × Vel × Vel => (0 : ℝ)) from measurable_const) measurable_fst
  exact Measurable.ite (measurableSet_Icc.preimage measurable_fst)
    ((free_continuous d).measurable.add hj) measurable_const

/-- Free transport is bounded by the weight `W`. -/
private theorem free_le_W {d : ℝ} (hd : 0 ≤ d) (t : ℝ) (x v : Vel) : free d t x v ≤ d * W t x v := by
  have h := W_transported t 0 x v
  simp only [flight, sub_zero] at h
  rw [free, ← h]
  exact datum_le_W hd _ _

/-- The constants of the weight `W` are small against `ε₁`. -/
private theorem small_constants {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) :
    8 * d * (Cg₀ + Cρ₀) ≤ 1 / 2 := by
  have := small_of_le hds
  have := Cρ₀_nonneg; have := Cg₀_nonneg
  nlinarith

/-- The signed map preserves the signed ball of radius `2d`. -/
private theorem signedSlabMap_ball {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (f : Gas)
    (hf : SBall W (2 * d) f) : SBall W (2 * d) (signedSlabMap d f) := by
  refine ⟨signedSlabMap_measurable d hf.1, fun t x v => ?_⟩
  have hw := (W_pos t x v).le
  have hR : 0 ≤ 2 * d := by positivity
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · simp only [signedSlabMap, ht, ↓reduceIte]
    have h1 : |free d t x v| ≤ d * W t x v := by
      rw [abs_of_pos (show 0 < free d t x v from datum_pos hd _ _)]
      exact free_le_W hd.le t x v
    have h2 := hf.integral_le W_lineWeight₀ Cρ₀_nonneg Cg₀_nonneg hR ht x v
    have hP := (W_lineWeight₀.majorant t x v).2
    have hs := small_constants hd hds
    have := Cρ₀_nonneg; have := Cg₀_nonneg
    have h3 : 2 * (2 * d) * (2 * d) * (Cg₀ * P v + Cρ₀ * W t x v) ≤ d * W t x v := by
      calc 2 * (2 * d) * (2 * d) * (Cg₀ * P v + Cρ₀ * W t x v)
          ≤ 2 * (2 * d) * (2 * d) * (Cg₀ * W t x v + Cρ₀ * W t x v) := by gcongr
        _ = d * (8 * d * (Cg₀ + Cρ₀)) * W t x v := by ring
        _ ≤ d * (1 / 2) * W t x v := by gcongr
        _ ≤ d * W t x v := by nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  · simp only [signedSlabMap, ht, ↓reduceIte, abs_zero]
    positivity

/-- The signed map halves weighted gaps in the ball of radius `2d`. -/
private theorem signedSlabMap_contract {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (f g : Gas)
    (hf : SBall W (2 * d) f) (hg : SBall W (2 * d) g) (D : ℝ) (hD : 0 ≤ D)
    (hgap : WGap W D f g) : WGap W (D / 2) (signedSlabMap d f) (signedSlabMap d g) := by
  intro t x v
  have hw := (W_pos t x v).le
  have hR : 0 ≤ 2 * d := by positivity
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · simp only [signedSlabMap, ht, ↓reduceIte, add_sub_add_left_eq_sub]
    have h2 := hf.integral_diff W_lineWeight₀ Cρ₀_nonneg Cg₀_nonneg hg hR hgap hD ht x v
    have hP := (W_lineWeight₀.majorant t x v).2
    have hs := small_constants hd hds
    have := Cρ₀_nonneg; have := Cg₀_nonneg
    refine h2.trans ?_
    calc 2 * (2 * d) * D * (Cg₀ * P v + Cρ₀ * W t x v)
        ≤ 2 * (2 * d) * D * (Cg₀ * W t x v + Cρ₀ * W t x v) := by gcongr
      _ = D * (8 * d * (Cg₀ + Cρ₀)) / 2 * W t x v := by ring
      _ ≤ D * (1 / 2) / 2 * W t x v := by gcongr
      _ ≤ D / 2 * W t x v := by nlinarith
  · simp only [signedSlabMap, ht, ↓reduceIte, sub_zero, abs_zero]
    positivity

/-- Every signed iterate lies in the signed ball of radius `2d`. -/
theorem signedIter_ball {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (n : ℕ) :
    SBall W (2 * d) (signedIter d n) := by
  induction n with
  | zero => exact SBall.zero W_pos (by positivity)
  | succ n ih => exact signedSlabMap_ball hd hds _ ih

/-- The zeroth signed iterate vanishes. -/
theorem signedIter_zero (d t : ℝ) (x v : Vel) : signedIter d 0 t x v = 0 := rfl

/-- The slab solution is a fixed point of the signed map. -/
theorem slabSol_signed_fixed {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) :
    signedSlabMap d (slabSol d) = slabSol d := by
  obtain ⟨-, hfix, -, -, -⟩ := slabSol_spec hd hds
  funext t x v
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · simp only [signedSlabMap, ht, ↓reduceIte]
    have h := (slabSol_mildLine hd hds (x - t • v, v)).equation t ht
    have hx : x - t • v + t • v = x := sub_add_cancel x (t • v)
    simp only [hx] at h
    rw [h, free]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    simp only [flight]
    congr 2
    rw [sub_smul]; abel
  · simp only [signedSlabMap, ht, ↓reduceIte]
    rw [← hfix, slabMap_out _ _ ht]

/-- The slab solution lies in the signed ball of radius `2d`. -/
private theorem slabSol_sball {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) : SBall W (2 * d) (slabSol d) := by
  obtain ⟨hb, hfix, -, -, hbd⟩ := slabSol_spec hd hds
  refine ⟨hb, fun t x v => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · rw [abs_of_nonneg (hbd t ht x v).1]; exact (hbd t ht x v).2.1
  · rw [← hfix, slabMap_out _ _ ht, abs_zero]
    exact mul_nonneg (by positivity) (W_pos t x v).le

/-- The signed iterates approach the slab solution geometrically in the
weighted supremum norm. -/
theorem signedIter_gap {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (n : ℕ) :
    WGap W (2 * d * (1 / 2) ^ n) (signedIter d n) (slabSol d) := by
  induction n with
  | zero =>
    intro t x v
    rw [signedIter_zero, zero_sub, abs_neg, pow_zero, mul_one]
    exact (slabSol_sball hd hds).2 t x v
  | succ n ih =>
    have h := signedSlabMap_contract hd hds _ _ (signedIter_ball hd hds n)
      (slabSol_sball hd hds) _ (by positivity) ih
    rw [slabSol_signed_fixed hd hds] at h
    rw [show 2 * d * (1 / 2 : ℝ) ^ (n + 1) = 2 * d * (1 / 2) ^ n / 2 by ring]
    exact h

/-- The signed iterates converge pointwise to the slab solution. -/
theorem signedIter_tendsto {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (t : ℝ) (x v : Vel) :
    Tendsto (fun n => signedIter d n t x v) atTop (𝓝 (slabSol d t x v)) := by
  have hz : Tendsto (fun n : ℕ => 2 * d * (1 / 2 : ℝ) ^ n * W t x v) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (2 * d)).mul_const (W t x v)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _)
    (fun n => ?_) hz)
  rw [Real.norm_eq_abs]
  exact signedIter_gap hd hds n t x v

end BoltzmannBlowup.Torus
