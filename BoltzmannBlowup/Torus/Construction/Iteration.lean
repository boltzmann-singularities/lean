module

public import BoltzmannBlowup.Torus.Defs

/-!
# Positive iteration in a general transported weight

The positive iteration `eq:map` (2.7) of §2.4. The whole-space library runs
the positive iteration in its Gaussian envelope. Here the weight `ω` is
arbitrary: it is positive, transported along free characteristics and
satisfies two line estimates on `[0,2]`, for its density and for its gain.
In the periodic box these follow from `eq:plane` (2.4) and `eq:gain` (2.6)
with `ω = W` and gain majorant `P`. The map contracts in the weighted
supremum norm, and its fixed point satisfies the sandwich `eq:sandwich` (2.8).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- Hypotheses on a transported weight `ω` with gain majorant `π` on `[0,2]`. -/
structure LineWeight (ω : Gas) (π : Vel → ℝ) (Cρ Cg : ℝ) : Prop where
  /-- Joint measurability. -/
  borel : BorelGas ω
  /-- Strict positivity. -/
  pos : ∀ t x v, 0 < ω t x v
  /-- Transport along free characteristics. -/
  transported : ∀ t s x v, ω s (flight t s x v) v = ω t x v
  /-- The gain majorant is non-negative and dominated by the weight. -/
  majorant : ∀ t x v, 0 ≤ π v ∧ π v ≤ ω t x v
  /-- The time integral of the density of `ω` along every line in `[0,2]`. -/
  density_line : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
    ∫⁻ s in Icc 0 t, ∫⁻ w, ENNReal.ofReal (ω s (flight t s x v) w) ≤ ENNReal.ofReal Cρ
  /-- The time integral of the gain of `ω` along every line in `[0,2]`. -/
  gain_line : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
    ∫⁻ s in Icc 0 t, ∫⁻ p, ENNReal.ofReal
        (ω s (flight t s x v) (postV v p.1 p.2.val) * ω s (flight t s x v) (postW v p.1 p.2.val))
        ∂collisionMeasure ≤ ENNReal.ofReal (Cg * π v)


/-! ### The weighted ball and the abstract iteration -/

/-- Nonnegative Borel densities bounded by `R` times the weight `ω`. -/
def WBall (ω : Gas) (R : ℝ) (f : Gas) : Prop :=
  BorelGas f ∧ ∀ t x v, f t x v ∈ Icc 0 (R * ω t x v)

/-- The weighted supremum of the difference of two densities is at most `D`. -/
def WGap (ω : Gas) (D : ℝ) (f g : Gas) : Prop :=
  ∀ t x v, |f t x v - g t x v| ≤ D * ω t x v

/-- The geometric iteration in a general positive weight: a self-map of the
weighted ball which halves weighted gaps has a fixed point in the ball, the
limit of its Picard iterates from zero. -/
theorem wball_iteration {ω : Gas} (hω : ∀ t x v, 0 < ω t x v) {R : ℝ} (hR : 0 ≤ R)
    (T : Gas → Gas) (hm : ∀ f, WBall ω R f → WBall ω R (T f))
    (hc : ∀ f g, WBall ω R f → WBall ω R g → ∀ D : ℝ, 0 ≤ D →
      WGap ω D f g → WGap ω (D / 2) (T f) (T g)) :
    ∃ f, WBall ω R f ∧ T f = f ∧
      (∀ t x v, Tendsto (fun n => picard T n t x v) atTop (𝓝 (f t x v))) ∧
      ∀ n, WGap ω (2 * R * (1 / 2) ^ n) (picard T n) f := by
  have hb (n : ℕ) : WBall ω R (picard T n) := by
    induction n with
    | zero =>
      exact ⟨measurable_const, fun t x v => ⟨le_rfl, mul_nonneg hR (hω t x v).le⟩⟩
    | succ n ih => exact hm _ ih
  have hstep (n : ℕ) : WGap ω (R * (1 / 2) ^ n) (picard T n) (picard T (n+1)) := by
    induction n with
    | zero =>
      intro t x v
      have h := (hb 1).2 t x v
      change |0 - picard T 1 t x v| ≤ _
      rw [zero_sub, abs_neg, abs_of_nonneg h.1, pow_zero, mul_one]
      exact h.2
    | succ n ih =>
      rw [show R * (1 / 2 : ℝ) ^ (n + 1) = R * (1 / 2) ^ n / 2 by ring]
      exact hc _ _ (hb n) (hb (n+1)) _ (by positivity) ih
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  have hs (t : ℝ) (x v : Vel) (n : ℕ) :
      dist (picard T n t x v) (picard T (n+1) t x v) ≤ R * ω t x v * (1 / 2) ^ n := by
    rw [Real.dist_eq, mul_right_comm]
    exact hstep n t x v
  have hex (t : ℝ) (x v : Vel) : ∃ a, Tendsto (fun n => picard T n t x v) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hhalf (hs t x v))
  choose f hf using hex
  have hfB : WBall ω R f := by
    refine ⟨?_, fun t x v => isClosed_Icc.mem_of_tendsto (hf t x v)
      (Eventually.of_forall fun n => (hb n).2 t x v)⟩
    exact measurable_of_tendsto_metrizable (f := fun (n : ℕ) (z : ℝ × Vel × Vel) =>
      picard T n z.1 z.2.1 z.2.2) (fun n => (hb n).1)
      (tendsto_pi_nhds.mpr fun z => hf z.1 z.2.1 z.2.2)
  have hrate (n : ℕ) : WGap ω (2 * R * (1 / 2) ^ n) (picard T n) f := by
    intro t x v
    rw [← Real.dist_eq]
    refine (dist_le_of_le_geometric_of_tendsto _ _ hhalf (hs t x v) (hf t x v) n).trans_eq ?_
    ring
  refine ⟨f, hfB, ?_, hf, hrate⟩
  funext t x v
  have ha : Tendsto (fun n => picard T (n+1) t x v) atTop (𝓝 (f t x v)) :=
    (hf t x v).comp (tendsto_add_atTop_nat 1)
  have hz : Tendsto (fun n : ℕ => 2 * R * (1 / 2 : ℝ) ^ n / 2 * ω t x v)
      atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hhalf).const_mul
      (2 * R)).div_const 2).mul_const (ω t x v)
  have he : |f t x v - T f t x v| ≤ 0 :=
    le_of_tendsto_of_tendsto (ha.sub_const (T f t x v)).abs hz
      (Eventually.of_forall fun n => hc _ _ (hb n) hfB _ (by positivity) (hrate n) t x v)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp he)).symm

/-! ### The constant kernel on a velocity slice -/

/-- The constant kernel carries no relative speed factor. -/
theorem kappa_rpow (u : Vel) : ‖u‖ ^ κ.γ = 1 := by
  simp [Kernel.constant]

/-- With the constant kernel the loss is the mass density. -/
theorem loss_kappa (f : Gas) (s : ℝ) (y v : Vel) : loss κ f s y v = ∫ w, f s y w := by
  simp only [loss, kappa_rpow, one_mul]

/-- With the constant kernel the gain integrand is the product of the post-collisional values. -/
theorem gainTerm_kappa (g h : Vel → ℝ) (v : Vel) (z : CollisionSpace) :
    gainTerm κ g h v z = g (postV v z.1 z.2.val) * h (postW v z.1 z.2.val) := by
  simp only [gainTerm, kappa_rpow, one_mul]

private theorem abs_integral_le_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hb : ∫⁻ a, ‖h a‖ₑ ∂μ ≤ ENNReal.ofReal C) :
    |∫ a, h a ∂μ| ≤ C := by
  have h' := (eNorm_integral_le_lintegral_eNorm h).trans hb
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hC] at h'

private theorem integrable_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable h μ)
    (hb : ∫⁻ a, ‖h a‖ₑ ∂μ ≤ ENNReal.ofReal C) : Integrable h μ :=
  ⟨hm, hb.trans_lt ENNReal.ofReal_lt_top⟩

private theorem integrable_of_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hm : Measurable h) (hn : ∀ a, 0 ≤ h a)
    (hb : ∫⁻ a, ENNReal.ofReal (h a) ∂μ < ⊤) : Integrable h μ := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change ∫⁻ a, ‖h a‖ₑ ∂μ < ⊤
  simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hn _)]
  exact hb

variable {ω : Gas} {R D : ℝ} {f g : Gas}

private theorem WBall.slice (hf : WBall ω R f) (s : ℝ) (y : Vel) :
    Measurable (f s y) :=
  hf.1.comp (show Measurable (fun w : Vel => (s, y, w)) by fun_prop)

/-- The loss of a density in the ball is controlled by the density of the weight. -/
theorem WBall.loss_enorm (hf : WBall ω R f) (hR : 0 ≤ R) (s : ℝ) (y v : Vel) :
    ‖loss κ f s y v‖ₑ ≤ ENNReal.ofReal R * ∫⁻ w, ENNReal.ofReal (ω s y w) := by
  rw [loss_kappa, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w => ?_)
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hR, abs_of_nonneg (hf.2 s y w).1]
  exact ENNReal.ofReal_le_ofReal (hf.2 s y w).2

/-- Lipschitz bound for the loss on a slice where the weight has finite mass. -/
private theorem WBall.loss_diff_enorm (hω : BorelGas ω) (hω0 : ∀ t x v, 0 < ω t x v)
    (hf : WBall ω R f) (hg : WBall ω R g)
    (hgap : WGap ω D f g) (hD : 0 ≤ D) (s : ℝ) (y v : Vel)
    (hfin : ∫⁻ w, ENNReal.ofReal (ω s y w) < ⊤) :
    ‖loss κ f s y v - loss κ g s y v‖ₑ ≤ ENNReal.ofReal D * ∫⁻ w, ENNReal.ofReal (ω s y w) := by
  have hωi : Integrable (ω s y) := integrable_of_lintegral_ofReal
    (hω.comp (show Measurable (fun w : Vel => (s, y, w)) by fun_prop)) (fun w => (hω0 s y w).le)
    hfin
  have hfi : Integrable (f s y) := (hωi.const_mul R).mono' (hf.slice s y).aestronglyMeasurable
    (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 s y w).1]; exact (hf.2 s y w).2)
  have hgi : Integrable (g s y) := (hωi.const_mul R).mono' (hg.slice s y).aestronglyMeasurable
    (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg.2 s y w).1]; exact (hg.2 s y w).2)
  rw [loss_kappa, loss_kappa, ← integral_sub hfi hgi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w => ?_)
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hD]
  exact ENNReal.ofReal_le_ofReal (hgap s y w)

/-- The gain of `ω` on a slice. -/
def slabGainWeight (ω : Gas) (s : ℝ) (y v : Vel) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (ω s y (postV v p.1 p.2.val) * ω s y (postW v p.1 p.2.val))
    ∂collisionMeasure

/-- The gain of a density in the ball is controlled by the gain of the weight. -/
theorem WBall.gain_enorm (hω0 : ∀ t x v, 0 < ω t x v) (hf : WBall ω R f) (hR : 0 ≤ R) (s : ℝ) (y v : Vel) :
    ‖gain κ f f s y v‖ₑ ≤ ENNReal.ofReal (R * R) * slabGainWeight ω s y v := by
  rw [slabGainWeight, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun p => ?_)
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (mul_nonneg hR hR), gainTerm_kappa]
  have h₁ := hf.2 s y (postV v p.1 p.2.val)
  have h₂ := hf.2 s y (postW v p.1 p.2.val)
  rw [abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul h₁.2 h₂.2 h₂.1
    ((mul_nonneg hR (hω0 _ _ _).le))).trans_eq (by ring))

/-- Lipschitz bound for the gain on a slice where the weight has finite gain. -/
private theorem WBall.gain_diff_enorm (hω : BorelGas ω) (hω0 : ∀ t x v, 0 < ω t x v)
    (hf : WBall ω R f) (hg : WBall ω R g) (hR : 0 ≤ R)
    (hgap : WGap ω D f g) (hD : 0 ≤ D) (s : ℝ) (y v : Vel)
    (hfin : slabGainWeight ω s y v < ⊤) :
    ‖gain κ f f s y v - gain κ g g s y v‖ₑ ≤
      ENNReal.ofReal (2 * R * D) * slabGainWeight ω s y v := by
  let Ω := fun p : CollisionSpace => ω s y (postV v p.1 p.2.val) * ω s y (postW v p.1 p.2.val)
  have hΩm : Measurable Ω :=
    (hω.comp (show Measurable (fun p : CollisionSpace => (s, y, postV v p.1 p.2.val)) by
      unfold postV; fun_prop)).mul
    (hω.comp (show Measurable (fun p : CollisionSpace => (s, y, postW v p.1 p.2.val)) by
      unfold postW; fun_prop))
  have hΩi : Integrable Ω collisionMeasure := integrable_of_lintegral_ofReal hΩm
    (fun p => mul_nonneg (hω0 _ _ _).le (hω0 _ _ _).le) hfin
  have hi (F : Gas) (hF : WBall ω R F) :
      Integrable (gainTerm κ (F s y) (F s y) v) collisionMeasure := by
    refine (hΩi.const_mul (R * R)).mono' ((gainTerm_measurable κ hF.1 hF.1).comp
      (show Measurable (fun z : CollisionSpace => ((s, y, v), z)) by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, gainTerm_kappa]
    have h₁ := hF.2 s y (postV v p.1 p.2.val)
    have h₂ := hF.2 s y (postW v p.1 p.2.val)
    rw [abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
    exact (mul_le_mul h₁.2 h₂.2 h₂.1 (mul_nonneg hR (hω0 _ _ _).le)).trans_eq (by ring)
  unfold gain
  rw [← integral_sub (hi f hf) (hi g hg), slabGainWeight,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun p => ?_)
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [gainTerm_kappa]
  have h₁ := hf.2 s y (postV v p.1 p.2.val)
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
          f s y (postW v p.1 p.2.val) +
        g s y (postV v p.1 p.2.val) *
          |f s y (postW v p.1 p.2.val) - g s y (postW v p.1 p.2.val)| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h₂.1, abs_of_nonneg h₃.1]
    _ ≤ (D * ω s y (postV v p.1 p.2.val)) * (R * ω s y (postW v p.1 p.2.val)) +
        (R * ω s y (postV v p.1 p.2.val)) * (D * ω s y (postW v p.1 p.2.val)) :=
      add_le_add (mul_le_mul d₁ h₂.2 h₂.1 (by positivity))
        (mul_le_mul h₃.2 d₂ (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-! ### Estimates along a free line -/

variable {π : Vel → ℝ} {Cρ Cg : ℝ}

private theorem lineLoss_measurable (hf : BorelGas f) (t : ℝ) (x v : Vel) :
    Measurable (fun s => loss κ f s (flight t s x v) v) := by
  have hp : Measurable fun s : ℝ => (s, flight t s x v, v) := by unfold flight; fun_prop
  have hm := (loss_measurable κ hf).comp hp
  simp only [Function.comp_def] at hm
  exact hm

private theorem lineDensity_measurable (hω : BorelGas ω) (t : ℝ) (x v : Vel) :
    Measurable (fun s => ∫⁻ w, ENNReal.ofReal (ω s (flight t s x v) w)) :=
  Measurable.lintegral_prod_right'
    (f := fun q : ℝ × Vel => ENNReal.ofReal (ω q.1 (flight t q.1 x v) q.2))
    (ENNReal.measurable_ofReal.comp (hω.comp
      (show Measurable fun q : ℝ × Vel => (q.1, flight t q.1 x v, q.2) by unfold flight; fun_prop)))

private theorem lineGainWeight_measurable (hω : BorelGas ω) (t : ℝ) (x v : Vel) :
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

/-- The loss along a line is controlled by the density estimate of the weight. -/
private theorem WBall.lineLoss_lintegral (hω : LineWeight ω π Cρ Cg) (hf : WBall ω R f) (hR : 0 ≤ R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ s in Icc u t, ‖loss κ f s (flight t s x v) v‖ₑ ≤ ENNReal.ofReal (R * Cρ) := by
  refine (lintegral_mono_set (Icc_subset_Icc hu le_rfl)).trans
    ((lintegral_mono fun s => hf.loss_enorm hR s _ v).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hR]
  gcongr
  exact hω.density_line t ht x v

/-- The loss is integrable along every line of the slab. -/
private theorem WBall.lineLoss_integrable (hω : LineWeight ω π Cρ Cg) (hf : WBall ω R f) (hR : 0 ≤ R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun s => loss κ f s (flight t s x v) v) (Icc u t) :=
  integrable_of_lintegral (lineLoss_measurable hf.1 t x v).aestronglyMeasurable
    (hf.lineLoss_lintegral hω hR ht x v hu)

/-- The integrated loss of a density in the ball is nonnegative. -/
private theorem WBall.lineLoss_nonneg (hf : WBall ω R f) (u t : ℝ) (x v : Vel) :
    0 ≤ ∫ s in Icc u t, loss κ f s (flight t s x v) v :=
  integral_nonneg fun s => by
    rw [loss_kappa]; exact integral_nonneg fun w => (hf.2 _ _ w).1

/-- Upper bound for the integrated loss. -/
private theorem WBall.lineLoss_le (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ) (hf : WBall ω R f)
    (hR : 0 ≤ R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) {u : ℝ} (hu : 0 ≤ u) :
    ∫ s in Icc u t, loss κ f s (flight t s x v) v ≤ R * Cρ :=
  (le_abs_self _).trans (abs_integral_le_of_lintegral (mul_nonneg hR hCρ)
    (hf.lineLoss_lintegral hω hR ht x v hu))

/-- Lipschitz bound for the integrated loss. -/
private theorem WBall.lineLoss_diff (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ) (hf : WBall ω R f)
    (hg : WBall ω R g) (hR : 0 ≤ R) (hgap : WGap ω D f g) (hD : 0 ≤ D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) {u : ℝ} (hu : 0 ≤ u) :
    |(∫ s in Icc u t, loss κ f s (flight t s x v) v) -
      ∫ s in Icc u t, loss κ g s (flight t s x v) v| ≤ D * Cρ := by
  rw [← integral_sub (hf.lineLoss_integrable hω hR ht x v hu)
    (hg.lineLoss_integrable hω hR ht x v hu)]
  refine abs_integral_le_of_lintegral (mul_nonneg hD hCρ) ?_
  have hsub : Icc u t ⊆ Icc 0 t := Icc_subset_Icc hu le_rfl
  have hfin : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ∫⁻ w, ENNReal.ofReal (ω s (flight t s x v) w) < ⊤ :=
    ae_lt_top' (lineDensity_measurable hω.borel t x v).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hω.density_line t ht x v))
  have hae : ∀ᵐ s ∂volume.restrict (Icc u t),
      ‖loss κ f s (flight t s x v) v - loss κ g s (flight t s x v) v‖ₑ ≤
        ENNReal.ofReal D * ∫⁻ w, ENNReal.ofReal (ω s (flight t s x v) w) :=
    ae_restrict_of_ae_restrict_of_subset hsub (by
      filter_upwards [hfin] with s hs
      exact hf.loss_diff_enorm hω.borel hω.pos hg hgap hD s _ v hs)
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hD]
  gcongr
  exact (lintegral_mono_set hsub).trans (hω.density_line t ht x v)

/-- The attenuation of a density in the ball is at most one. -/
theorem WBall.attenuation_le_one (hf : WBall ω R f) (u t : ℝ) (x v : Vel) :
    attenuation κ f u t x v ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf.lineLoss_nonneg u t x v))

/-- Lower bound for the attenuation. -/
theorem WBall.attenuation_lower (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ) (hf : WBall ω R f)
    (hR : 0 ≤ R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-(R * Cρ)) ≤ attenuation κ f u t x v :=
  Real.exp_le_exp.mpr (neg_le_neg (hf.lineLoss_le hω hCρ hR ht x v hu))

private theorem exp_neg_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have aux (a b : ℝ) (ha : 0 ≤ a) :
      Real.exp (-a) - Real.exp (-b) ≤ |a - b| := by
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b)) (Real.exp_pos (-a)).le
    rw [← Real.exp_add, show -a + (a - b) = -b by ring] at hm
    have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (a - b)) (Real.exp_pos (-a)).le
    have h₂ := mul_le_of_le_one_left (abs_nonneg (a - b))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    linarith only [hm,h₁,h₂]
  have h := aux y x hy
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith only [h], aux x y hx⟩

/-- Lipschitz bound for the attenuation. -/
theorem WBall.attenuation_lipschitz (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ)
    (hf : WBall ω R f) (hg : WBall ω R g) (hR : 0 ≤ R) (hgap : WGap ω D f g) (hD : 0 ≤ D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) {u : ℝ} (hu : 0 ≤ u) :
    |attenuation κ f u t x v - attenuation κ g u t x v| ≤ D * Cρ :=
  (exp_neg_lipschitz (hf.lineLoss_nonneg u t x v) (hg.lineLoss_nonneg u t x v)).trans
    (hf.lineLoss_diff hω hCρ hg hR hgap hD ht x v hu)

private theorem dampedGain_measurable (hf : BorelGas f) (t : ℝ) (x v : Vel) :
    Measurable (fun u => attenuation κ f u t x v * gain κ f f u (flight t u x v) v) := by
  have ha := (attenuation_measurable κ hf).comp
    (show Measurable (fun u : ℝ => (u,t,x,v)) by fun_prop)
  have hg := (BoltzmannBlowup.gain_measurable κ hf hf).comp
    (show Measurable (fun u : ℝ => (u,flight t u x v,v)) by unfold flight; fun_prop)
  exact ha.mul hg

/-- The damped gain is controlled by the gain of the weight. -/
private theorem WBall.dampedGain_enorm (hω0 : ∀ t x v, 0 < ω t x v) (hf : WBall ω R f) (hR : 0 ≤ R)
    (u t : ℝ) (x v : Vel) :
    ‖attenuation κ f u t x v * gain κ f f u (flight t u x v) v‖ₑ ≤
      ENNReal.ofReal (R * R) * slabGainWeight ω u (flight t u x v) v := by
  refine le_trans ?_ (hf.gain_enorm hω0 hR u _ v)
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul,
    abs_of_pos (attenuation_pos _ _ _ _ _ _)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left (abs_nonneg _) (hf.attenuation_le_one u t x v))

/-- The damped gain along a line is controlled by the gain estimate of the weight. -/
private theorem WBall.dampedGain_lintegral (hω : LineWeight ω π Cρ Cg) (hf : WBall ω R f) (hR : 0 ≤ R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    ∫⁻ u in Icc 0 t, ‖attenuation κ f u t x v * gain κ f f u (flight t u x v) v‖ₑ ≤
      ENNReal.ofReal (R * R * (Cg * π v)) := by
  refine (lintegral_mono fun u => hf.dampedGain_enorm hω.pos hR u t x v).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (mul_nonneg hR hR)]
  gcongr
  exact hω.gain_line t ht x v

/-- The integral term of the positive map is nonnegative. -/
theorem WBall.integratedGain_nonneg (hf : WBall ω R f) (t : ℝ) (x v : Vel) :
    0 ≤ integratedGain κ f t x v :=
  integral_nonneg fun _ => mul_nonneg (attenuation_pos _ _ _ _ _ _).le
    (gain_nonneg κ v (fun w => (hf.2 _ _ w).1) (fun w => (hf.2 _ _ w).1))

/-- Quadratic bound for the integral term of the positive map. -/
theorem WBall.integratedGain_le (hω : LineWeight ω π Cρ Cg) (hCg : 0 ≤ Cg) (hf : WBall ω R f)
    (hR : 0 ≤ R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    integratedGain κ f t x v ≤ R * R * (Cg * π v) := by
  have hπ := (hω.majorant 0 x v).1
  exact (le_abs_self _).trans (abs_integral_le_of_lintegral (by positivity)
    (hf.dampedGain_lintegral hω hR ht x v))

/-- Lipschitz bound for the integral term of the positive map. -/
theorem WBall.integratedGain_diff (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ) (hCg : 0 ≤ Cg)
    (hf : WBall ω R f) (hg : WBall ω R g) (hR : 0 ≤ R) (hgap : WGap ω D f g) (hD : 0 ≤ D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    |integratedGain κ f t x v - integratedGain κ g t x v| ≤
      (D * Cρ * (R * R) + 2 * R * D) * (Cg * π v) := by
  have hπ := (hω.majorant 0 x v).1
  have hif := integrable_of_lintegral (dampedGain_measurable hf.1 t x v).aestronglyMeasurable
    (hf.dampedGain_lintegral hω hR ht x v)
  have hig := integrable_of_lintegral (dampedGain_measurable hg.1 t x v).aestronglyMeasurable
    (hg.dampedGain_lintegral hω hR ht x v)
  unfold integratedGain
  rw [← integral_sub hif hig]
  refine abs_integral_le_of_lintegral (by positivity) ?_
  have hfin : ∀ᵐ u ∂volume.restrict (Icc 0 t), slabGainWeight ω u (flight t u x v) v < ⊤ :=
    ae_lt_top' (lineGainWeight_measurable hω.borel t x v).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hω.gain_line t ht x v))
  have hae : ∀ᵐ u ∂volume.restrict (Icc 0 t),
      ‖attenuation κ f u t x v * gain κ f f u (flight t u x v) v -
        attenuation κ g u t x v * gain κ g g u (flight t u x v) v‖ₑ ≤
      ENNReal.ofReal (D * Cρ * (R * R) + 2 * R * D) * slabGainWeight ω u (flight t u x v) v := by
    filter_upwards [hfin, ae_restrict_mem measurableSet_Icc] with u hu hut
    have hA := hf.attenuation_lipschitz hω hCρ hg hR hgap hD ht x v hut.1
    have hAg0 := (attenuation_pos κ g u t x v).le
    have hAg1 := hg.attenuation_le_one u t x v
    set Af := attenuation κ f u t x v
    set Ag := attenuation κ g u t x v
    set Gf := gain κ f f u (flight t u x v) v
    set Gg := gain κ g g u (flight t u x v) v
    have hreal : |Af * Gf - Ag * Gg| ≤ D * Cρ * |Gf| + |Gf - Gg| := by
      calc |Af * Gf - Ag * Gg| = |(Af - Ag) * Gf + Ag * (Gf - Gg)| := by congr 1; ring
        _ ≤ |Af - Ag| * |Gf| + Ag * |Gf - Gg| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hAg0])
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
          (mul_le_of_le_one_left (abs_nonneg _) hAg1)
    rw [Real.eNorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_mul (by positivity),
      ← Real.eNorm_eq_ofReal_abs, ← Real.eNorm_eq_ofReal_abs]
    refine (add_le_add (mul_le_mul_right (hf.gain_enorm hω.pos hR u _ v) _)
      (hf.gain_diff_enorm hω.borel hω.pos hg hR hgap hD u _ v hu)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact hω.gain_line t ht x v

/-- The positive map `eq:map` (2.7) on the slab `[0,2]`, extended by zero. -/
def slabMap (a : Vel → Vel → ℝ) (f : Gas) : Gas :=
  fun t x v => if t ∈ Icc (0 : ℝ) 2 then BoltzmannBlowup.positiveMap κ a f t x v else 0

/-- The slab map on the slab. -/
theorem slabMap_eq (a : Vel → Vel → ℝ) (f : Gas) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    slabMap a f t x v = attenuation κ f 0 t x v * a (x - t • v) v + integratedGain κ f t x v := by
  simp only [slabMap, BoltzmannBlowup.positiveMap]
  rw [ite_eq_left ht, ite_eq_left ht.1]

/-- The slab map vanishes off the slab. -/
theorem slabMap_out (a : Vel → Vel → ℝ) (f : Gas) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 2) (x v : Vel) :
    slabMap a f t x v = 0 :=
  ite_eq_right ht

/-- The slab map acts on Borel representatives. -/
theorem slabMap_measurable {a : Vel → Vel → ℝ} (ha : Continuous (fun z : Vel × Vel => a z.1 z.2))
    {f : Gas} (hf : BorelGas f) : BorelGas (slabMap a f) :=
  Measurable.ite (measurableSet_Icc.preimage measurable_fst) (positiveMap_measurable κ ha hf)
    measurable_const

private theorem LineWeight.initial (hω : LineWeight ω π Cρ Cg) (t : ℝ) (x v : Vel) :
    ω 0 (x - t • v) v = ω t x v := by
  have h := hω.transported t 0 x v
  rwa [flight, sub_zero] at h

/-- The slab map preserves the ball of radius `2d`. -/
theorem slabMap_ball (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ) (hCg : 0 ≤ Cg)
    {a : Vel → Vel → ℝ} (ha : Continuous (fun z : Vel × Vel => a z.1 z.2))
    {d : ℝ} (hab : ∀ x v, 0 ≤ a x v ∧ a x v ≤ d * ω 0 x v)
    (hd : 0 < d) (hsmall : 16 * d * (Cρ + Cg + 1) ≤ 1) (f : Gas) (hf : WBall ω (2 * d) f) :
    WBall ω (2 * d) (slabMap a f) := by
  refine ⟨slabMap_measurable ha hf.1, fun t x v => ?_⟩
  have hw := (hω.pos t x v).le
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · rw [slabMap_eq a f ht]
    obtain ⟨ha0, ha1⟩ := hab (x - t • v) v
    rw [hω.initial] at ha1
    have hA1 := hf.attenuation_le_one 0 t x v
    have hA0 := (attenuation_pos κ f 0 t x v).le
    have hI0 := hf.integratedGain_nonneg t x v
    have hI1 := hf.integratedGain_le hω hCg (by positivity) ht x v
    obtain ⟨hπ0, hπ1⟩ := hω.majorant t x v
    refine ⟨add_nonneg (mul_nonneg hA0 ha0) hI0, ?_⟩
    have h1 := (mul_le_of_le_one_left ha0 hA1).trans ha1
    have hc : 4 * d * Cg ≤ 1 := by nlinarith [mul_nonneg hd.le hCρ, mul_nonneg hd.le hCg]
    have h2 : 2 * d * (2 * d) * (Cg * π v) ≤ d * ω t x v := by
      calc 2 * d * (2 * d) * (Cg * π v) = d * (4 * d * Cg) * π v := by ring
        _ ≤ d * 1 * ω t x v := by gcongr
        _ = d * ω t x v := by ring
    linarith
  · rw [slabMap_out a f ht]
    exact ⟨le_rfl, by positivity⟩

/-- The slab map halves weighted gaps in the ball of radius `2d`. -/
theorem slabMap_contract (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ) (hCg : 0 ≤ Cg)
    {a : Vel → Vel → ℝ} {d : ℝ} (hab : ∀ x v, 0 ≤ a x v ∧ a x v ≤ d * ω 0 x v)
    (hd : 0 < d) (hsmall : 16 * d * (Cρ + Cg + 1) ≤ 1) (f g : Gas)
    (hf : WBall ω (2 * d) f) (hg : WBall ω (2 * d) g) (D : ℝ) (hD : 0 ≤ D)
    (hgap : WGap ω D f g) : WGap ω (D / 2) (slabMap a f) (slabMap a g) := by
  intro t x v
  have hw := (hω.pos t x v).le
  have hR : 0 ≤ 2 * d := by positivity
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · rw [slabMap_eq a f ht, slabMap_eq a g ht]
    have hA := hf.attenuation_lipschitz hω hCρ hg hR hgap hD ht x v le_rfl
    have hI := hf.integratedGain_diff hω hCρ hCg hg hR hgap hD ht x v
    obtain ⟨ha0, ha1⟩ := hab (x - t • v) v
    rw [hω.initial] at ha1
    obtain ⟨hπ0, hπ1⟩ := hω.majorant t x v
    have hX : d * Cρ ≤ 1 / 16 := by nlinarith [mul_nonneg hd.le hCρ, mul_nonneg hd.le hCg]
    have hY : d * Cg ≤ 1 / 16 := by nlinarith [mul_nonneg hd.le hCρ, mul_nonneg hd.le hCg]
    have hXY := mul_le_mul hX hY (mul_nonneg hd.le hCg) (by norm_num)
    have hK : d * Cρ + 4 * (d * Cρ) * (d * Cg) + 4 * (d * Cg) ≤ 1 / 2 := by linarith
    calc |attenuation κ f 0 t x v * a (x - t • v) v + integratedGain κ f t x v -
          (attenuation κ g 0 t x v * a (x - t • v) v + integratedGain κ g t x v)|
        = |(attenuation κ f 0 t x v - attenuation κ g 0 t x v) * a (x - t • v) v +
          (integratedGain κ f t x v - integratedGain κ g t x v)| := by congr 1; ring
      _ ≤ |attenuation κ f 0 t x v - attenuation κ g 0 t x v| * a (x - t • v) v +
          |integratedGain κ f t x v - integratedGain κ g t x v| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg ha0])
      _ ≤ D * Cρ * (d * ω t x v) +
          (D * Cρ * (2 * d * (2 * d)) + 2 * (2 * d) * D) * (Cg * π v) :=
        add_le_add (mul_le_mul hA ha1 ha0 (by positivity)) hI
      _ = D * Cρ * (d * ω t x v) + D * (4 * (d * Cρ) + 4) * d * (Cg * π v) := by ring
      _ ≤ D * Cρ * (d * ω t x v) + D * (4 * (d * Cρ) + 4) * d * (Cg * ω t x v) := by gcongr
      _ = D * ω t x v * (d * Cρ + 4 * (d * Cρ) * (d * Cg) + 4 * (d * Cg)) := by ring
      _ ≤ D * ω t x v * (1 / 2) := by gcongr
      _ = D / 2 * ω t x v := by ring
  · rw [slabMap_out a f ht, slabMap_out a g ht, sub_zero, abs_zero]
    positivity

/-- Existence of the fixed point of `eq:map` (2.7) in the weighted ball, the
sandwich `eq:sandwich` (2.8), convergence of the Picard iterates from zero and periodicity. -/
theorem exists_slab_solution {ω : Gas} {π : Vel → ℝ} {Cρ Cg d : ℝ}
    (hω : LineWeight ω π Cρ Cg) (hCρ : 0 ≤ Cρ) (hCg : 0 ≤ Cg)
    {a : Vel → Vel → ℝ} (ha : Continuous (fun z : Vel × Vel => a z.1 z.2))
    (hab : ∀ x v, 0 ≤ a x v ∧ a x v ≤ d * ω 0 x v)
    (hd : 0 < d) (hsmall : 16 * d * (Cρ + Cg + 1) ≤ 1) :
    ∃ f : Gas, BorelGas f ∧ slabMap a f = f ∧
      (∀ t x v, Tendsto (fun n => picard (slabMap a) n t x v) atTop (𝓝 (f t x v))) ∧
      ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
        0 ≤ f t x v ∧ f t x v ≤ 2 * d * ω t x v ∧
        Real.exp (-(2 * d * Cρ)) * a (x - t • v) v ≤ f t x v ∧
        f t x v ≤ a (x - t • v) v + 4 * d ^ 2 * Cg * π v := by
  obtain ⟨f, hfB, hfix, hlim, -⟩ := wball_iteration hω.pos (by positivity : 0 ≤ 2 * d)
    (slabMap a) (slabMap_ball hω hCρ hCg ha hab hd hsmall)
    (slabMap_contract hω hCρ hCg hab hd hsmall)
  refine ⟨f, hfB.1, hfix, hlim, fun t ht x v => ?_⟩
  have he := slabMap_eq a f ht x v
  rw [hfix] at he
  obtain ⟨ha0, -⟩ := hab (x - t • v) v
  have hA0 := hfB.attenuation_lower hω hCρ (by positivity) ht x v le_rfl
  have hA1 := hfB.attenuation_le_one 0 t x v
  have hI0 := hfB.integratedGain_nonneg t x v
  have hI1 := hfB.integratedGain_le hω hCg (by positivity) ht x v
  refine ⟨(hfB.2 t x v).1, (hfB.2 t x v).2, ?_, ?_⟩
  · rw [he]
    exact (mul_le_mul_of_nonneg_right hA0 ha0).trans (le_add_of_nonneg_right hI0)
  · rw [he]
    have h1 := mul_le_of_le_one_left ha0 hA1
    have h2 : 2 * d * (2 * d) * (Cg * π v) = 4 * d ^ 2 * Cg * π v := by ring
    linarith

private theorem flight_lat (t s : ℝ) (x v : Vel) (k : Lattice) :
    flight t s (x + lat k) v = flight t s x v + lat k := by
  unfold flight; abel

/-- The slab map sends periodic densities to periodic densities. -/
theorem slabMap_periodic {a : Vel → Vel → ℝ} (ha : ∀ x v (k : Lattice), a (x + lat k) v = a x v)
    {f : Gas} (hf : Periodic f) : Periodic (slabMap a f) := by
  intro t x v k
  have hf' : ∀ t x v (k : Lattice), f t (x + lat k) v = f t x v := hf
  have hloss : ∀ s y w, loss κ f s (y + lat k) w = loss κ f s y w := fun s y w => by
    simp only [loss, hf']
  have hgain : ∀ s y w, gain κ f f s (y + lat k) w = gain κ f f s y w := fun s y w => by
    simp only [gain, gainTerm, hf']
  have hatt : ∀ u, attenuation κ f u t (x + lat k) v = attenuation κ f u t x v := fun u => by
    simp only [attenuation, flight_lat, hloss]
  have hig : integratedGain κ f t (x + lat k) v = integratedGain κ f t x v := by
    simp only [integratedGain, hatt, flight_lat, hgain]
  have hx : x + lat k - t • v = (x - t • v) + lat k := by abel
  simp only [slabMap, BoltzmannBlowup.positiveMap, hatt, hig, hx, ha]

/-- Periodicity propagates from the datum and the weight to the fixed point. -/
theorem slab_solution_periodic {a : Vel → Vel → ℝ}
    (ha : ∀ x v (k : Lattice), a (x + lat k) v = a x v) (f : Gas) (hf : slabMap a f = f)
    (hlim : ∀ t x v, Tendsto (fun n => picard (slabMap a) n t x v) atTop (𝓝 (f t x v))) :
    Periodic f := by
  -- the fixed-point identity is not needed: the limit of periodic iterates is periodic
  have _ := hf
  have hper (n : ℕ) : Periodic (picard (slabMap a) n) := by
    induction n with
    | zero => intro t x v k; rfl
    | succ n ih => exact slabMap_periodic ha ih
  intro t x v k
  have h := hlim t (x + lat k) v
  have hfun : (fun n => picard (slabMap a) n t (x + lat k) v) =
      fun n => picard (slabMap a) n t x v := funext fun n => hper n t x v k
  rw [hfun] at h
  exact tendsto_nhds_unique h (hlim t x v)

end BoltzmannBlowup.Torus
