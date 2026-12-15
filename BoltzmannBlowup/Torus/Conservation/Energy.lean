module

public import BoltzmannBlowup.Torus.Construction.Slab
public import BoltzmannBlowup.Torus.Conservation.FreeTransport
public import BoltzmannBlowup.Conservation.Balance
public import BoltzmannBlowup.Data.Moments

/-!
# The kinetic energy of the slab solution

The energy iteration of §2.5. The majorant `P` has infinite energy, so the
energy bound is obtained from the iteration itself. Exchanging incoming and
outgoing velocities gives `∫ V² Q⁺(h,h) dv = ρ_h ∫ V² h dv`; with the density
bound `eq:plane` (2.4) and the free shear on the torus the energies
`E_n(t) = ∬ V² fⁿ(t)` of the Picard iterates of `eq:map` (2.7) satisfy
`sup E_{n+1} ≤ E(0) + 6 ε C sup E_n`. Fatou's lemma passes the bound to the
limit, and both collision terms are then integrable against `V²` in time and
phase space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-! ### Generalities -/

/-- The extended integral dominates the real integral of a nonnegative function. -/
theorem conservation_ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : ∀ a, 0 ≤ g a) : ENNReal.ofReal (∫ a, g a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂μ := by
  by_cases h : Integrable g μ
  · rw [ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ hg)]
  · rw [integral_undef h, ENNReal.ofReal_zero]; exact bot_le

/-- Tonelli and the free shear on the torus for a source integrated along free lines. -/
theorem conservation_lintegral_phase_line {F : ℝ × Vel × Vel → ℝ≥0∞} (hF : Measurable F)
    (hp : ∀ u x v (k : Lattice), F (u, x + lat k, v) = F (u, x, v)) (I : Set ℝ) (c : ℝ) :
    ∫⁻ z, (∫⁻ u in I, F (u, z.1 + (u - c) • z.2, z.2)) ∂phase = ∫⁻ u in I, ∫⁻ z, F (u, z) ∂phase := by
  rw [lintegral_lintegral_swap (f := fun (z : Vel × Vel) (u : ℝ) => F (u, z.1 + (u - c) • z.2, z.2))
    (hF.comp (show Measurable (fun p : (Vel × Vel) × ℝ =>
      (p.2, p.1.1 + (p.2 - c) • p.1.2, p.1.2)) by fun_prop)).aemeasurable]
  refine lintegral_congr fun u => ?_
  exact conservation_lintegral_phase_shear (F := fun z => F (u, z))
    (hF.comp (show Measurable (fun z : Vel × Vel => (u, z)) by fun_prop))
    (fun x v k => hp u x v k) (u - c)

/-- The gain of a periodic gas is periodic. -/
theorem conservation_gain_periodic {g : Gas} (hg : Periodic g) (s : ℝ) (y v : Vel) (k : Lattice) :
    gain κ g g s (y + lat k) v = gain κ g g s y v := by
  have hg' : ∀ t x v (k : Lattice), g t (x + lat k) v = g t x v := hg
  simp only [gain, gainTerm, hg']

/-- The loss of a periodic gas is periodic. -/
theorem conservation_loss_periodic {g : Gas} (hg : Periodic g) (s : ℝ) (y v : Vel) (k : Lattice) :
    loss κ g s (y + lat k) v = loss κ g s y v := by
  have hg' : ∀ t x v (k : Lattice), g t (x + lat k) v = g t x v := hg
  simp only [loss, hg']

/-- A nonnegative measurable collision invariant. -/
structure ConservationInvariant (φ : Vel → ℝ) : Prop where
  /-- Measurability. -/
  measurable : Measurable φ
  /-- Nonnegativity. -/
  nonneg : ∀ v, 0 ≤ φ v
  /-- Conservation at each collision. -/
  invariant : ∀ v w σ : Vel, ‖σ‖ = 1 → φ (postV v w σ) + φ (postW v w σ) = φ v + φ w

/-- The energy weight `V² = 1 + |v|²` is a collision invariant. -/
theorem conservation_invariant_sq : ConservationInvariant (fun v => bracket v ^ 2) where
  measurable := by unfold bracket; fun_prop
  nonneg := fun v => sq_nonneg _
  invariant := fun v w σ hσ => by
    simp only [bracket_sq]; linarith [collision_energy v w σ hσ]

/-! ### The density constant -/

/-- The constant of the density bound `eq:plane` (2.4) for `W`. -/
def conservationCd : ℝ := Classical.choose density_estimate

/-- The density constant is positive. -/
theorem conservationCd_pos : 0 < conservationCd := (Classical.choose_spec density_estimate).1

/-- The density bound `ρ_W ≤ C K` on `[0,2]` away from the focus. -/
private theorem conservationCd_spec : ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x : Vel,
    ∫⁻ w, ENNReal.ofReal (W t x w) ≤ ENNReal.ofReal (conservationCd * K t) :=
  (Classical.choose_spec density_estimate).2

/-- The time integral of `c K`. -/
theorem conservation_lintegral_K_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ u in Icc 0 t, ENNReal.ofReal (c * K u) ≤ ENNReal.ofReal (3 * c) := by
  calc ∫⁻ u in Icc 0 t, ENNReal.ofReal (c * K u)
      ≤ ∫⁻ u in Icc 0 2, ENNReal.ofReal (c * K u) := lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)
    _ = ENNReal.ofReal (∫ u in Icc 0 2, c * K u) :=
        (ofReal_integral_eq_lintegral_ofReal (K_integrableOn.const_mul c)
          (Eventually.of_forall fun u => mul_nonneg hc (K_nonneg u))).symm
    _ = ENNReal.ofReal (3 * c) := by
        rw [integral_const_mul, ← integral_K, intervalIntegral.integral_of_le zero_le_two,
          integral_Icc_eq_integral_Ioc, mul_comm]

/-! ### Slices -/

section Slice

variable {g : Gas} {d s : ℝ}

private theorem conservation_slice_measurable (hgB : BorelGas g) (s : ℝ) (y : Vel) : Measurable (g s y) :=
  hgB.comp (show Measurable (fun w : Vel => (s, y, w)) by fun_prop)

/-- The two velocity integrals exist on a slice inside the `2dW` ball, away from the focus. -/
theorem conservation_slice_integrable (hgB : BorelGas g) (hd : 0 ≤ d) (hs : s ∈ Icc (0 : ℝ) 2) (h1 : s ≠ 1)
    (hb : ∀ y w, 0 ≤ g s y w ∧ g s y w ≤ 2 * d * W s y w) (y : Vel) :
    (∀ v, Integrable (gainTerm κ (g s y) (g s y) v) collisionMeasure) ∧ Integrable (g s y) := by
  have hm := conservation_slice_measurable hgB s y
  obtain ⟨Cg, -, hgain⟩ := gain_estimate
  constructor
  · intro v
    have hgm : Measurable (gainTerm κ (g s y) (g s y) v) := by
      rw [show gainTerm κ (g s y) (g s y) v = fun p : CollisionSpace =>
          g s y (postV v p.1 p.2.val) * g s y (postW v p.1 p.2.val) from
        funext (gainTerm_kappa _ _ v)]
      exact (hm.comp (show Measurable fun p : CollisionSpace => postV v p.1 p.2.val by
        unfold postV; fun_prop)).mul (hm.comp (show Measurable fun p : CollisionSpace =>
          postW v p.1 p.2.val by unfold postW; fun_prop))
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    change ∫⁻ p, ‖gainTerm κ (g s y) (g s y) v p‖ₑ ∂collisionMeasure < ⊤
    calc ∫⁻ p, ‖gainTerm κ (g s y) (g s y) v p‖ₑ ∂collisionMeasure
        ≤ ∫⁻ p, ENNReal.ofReal (2 * d * (2 * d)) *
            ENNReal.ofReal (W s y (postV v p.1 p.2.val) * W s y (postW v p.1 p.2.val))
            ∂collisionMeasure := by
          refine lintegral_mono fun p => ?_
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity), gainTerm_kappa]
          have h₁ := hb y (postV v p.1 p.2.val)
          have h₂ := hb y (postW v p.1 p.2.val)
          rw [abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul h₁.2 h₂.2 h₂.1
            (by have := W_pos s y (postV v p.1 p.2.val); positivity)).trans_eq (by ring))
      _ = ENNReal.ofReal (2 * d * (2 * d)) * ∫⁻ p,
            ENNReal.ofReal (W s y (postV v p.1 p.2.val) * W s y (postW v p.1 p.2.val))
            ∂collisionMeasure := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((hgain s hs h1 y v).trans_lt ENNReal.ofReal_lt_top)
  · refine ⟨hm.aestronglyMeasurable, ?_⟩
    change ∫⁻ w, ‖g s y w‖ₑ < ⊤
    calc ∫⁻ w, ‖g s y w‖ₑ ≤ ∫⁻ w, ENNReal.ofReal (2 * d) * ENNReal.ofReal (W s y w) := by
          refine lintegral_mono fun w => ?_
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity),
            abs_of_nonneg (hb y w).1]
          exact ENNReal.ofReal_le_ofReal (hb y w).2
      _ = ENNReal.ofReal (2 * d) * ∫⁻ w, ENNReal.ofReal (W s y w) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((conservationCd_spec s hs h1 y).trans_lt ENNReal.ofReal_lt_top)

/-- The loss on a slice inside the `2dW` ball is at most `2 d C K`. -/
private theorem conservation_slice_loss_bound (hd : 0 ≤ d) (hs : s ∈ Icc (0 : ℝ) 2) (h1 : s ≠ 1)
    (hb : ∀ y w, 0 ≤ g s y w ∧ g s y w ≤ 2 * d * W s y w) (y v : Vel) :
    ENNReal.ofReal (loss κ g s y v) ≤ ENNReal.ofReal (2 * d * conservationCd * K s) := by
  rw [loss_kappa]
  refine (conservation_ofReal_integral_le fun w => (hb y w).1).trans ?_
  calc ∫⁻ w, ENNReal.ofReal (g s y w) ≤ ∫⁻ w, ENNReal.ofReal (2 * d) * ENNReal.ofReal (W s y w) :=
        lintegral_mono fun w => by
          rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hb y w).2
    _ = ENNReal.ofReal (2 * d) * ∫⁻ w, ENNReal.ofReal (W s y w) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * d) * ENNReal.ofReal (conservationCd * K s) := by
        gcongr; exact conservationCd_spec s hs h1 y
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

/-- The loss is nonnegative on a slice of a nonnegative gas. -/
theorem conservation_slice_loss_nonneg (hb : ∀ y w, 0 ≤ g s y w ∧ g s y w ≤ 2 * d * W s y w) (y v : Vel) :
    0 ≤ loss κ g s y v := by
  rw [loss_kappa]; exact integral_nonneg fun w => (hb y w).1

/-- The weighted phase-space integrals of gain and loss coincide on a slice. -/
theorem conservation_phase_balance {φ : Vel → ℝ} (hφ : ConservationInvariant φ)
    (hgB : BorelGas g) (hd : 0 ≤ d) (hs : s ∈ Icc (0 : ℝ) 2) (h1 : s ≠ 1)
    (hb : ∀ y w, 0 ≤ g s y w ∧ g s y w ≤ 2 * d * W s y w) :
    ∫⁻ z, ENNReal.ofReal (φ z.2 * gain κ g g s z.1 z.2) ∂phase =
      ∫⁻ z, ENNReal.ofReal (φ z.2 * (g s z.1 z.2 * loss κ g s z.1 z.2)) ∂phase := by
  have hG : Measurable fun z : Vel × Vel => ENNReal.ofReal (φ z.2 * gain κ g g s z.1 z.2) :=
    ((hφ.measurable.comp measurable_snd).mul ((BoltzmannBlowup.gain_measurable κ hgB hgB).comp
      (show Measurable (fun z : Vel × Vel => (s, z.1, z.2)) by fun_prop))).ennreal_ofReal
  have hL : Measurable fun z : Vel × Vel =>
      ENNReal.ofReal (φ z.2 * (g s z.1 z.2 * loss κ g s z.1 z.2)) :=
    ((hφ.measurable.comp measurable_snd).mul ((hgB.comp
      (show Measurable (fun z : Vel × Vel => (s, z.1, z.2)) by fun_prop)).mul
      ((loss_measurable κ hgB).comp
        (show Measurable (fun z : Vel × Vel => (s, z.1, z.2)) by fun_prop)))).ennreal_ofReal
  rw [lintegral_prod _ hG.aemeasurable, lintegral_prod _ hL.aemeasurable]
  refine lintegral_congr fun y => ?_
  obtain ⟨hgi, hli⟩ := conservation_slice_integrable hgB hd hs h1 hb y
  exact collision_balance κ g s y φ (conservation_slice_measurable hgB s y) (fun w => (hb y w).1)
    hφ.measurable hφ.nonneg hφ.invariant hgi
    (fun v => by simpa only [kappa_rpow, one_mul] using hli)

/-- The weighted phase-space integral of the loss is bounded by the moment times `2 d C K`. -/
theorem conservation_phase_loss_le {φ : Vel → ℝ} (hφ : ∀ v, 0 ≤ φ v) (hd : 0 ≤ d) (hs : s ∈ Icc (0 : ℝ) 2) (h1 : s ≠ 1)
    (hb : ∀ y w, 0 ≤ g s y w ∧ g s y w ≤ 2 * d * W s y w) :
    ∫⁻ z, ENNReal.ofReal (φ z.2 * (g s z.1 z.2 * loss κ g s z.1 z.2)) ∂phase ≤
      ENNReal.ofReal (2 * d * conservationCd * K s) * ∫⁻ z, ENNReal.ofReal (φ z.2 * g s z.1 z.2) ∂phase := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.ofReal_mul
    (mul_nonneg (hφ _) (hb z.1 z.2).1)]
  exact mul_le_mul' le_rfl (conservation_slice_loss_bound hd hs h1 hb z.1 z.2)

end Slice

/-! ### The datum -/

/-- The kinetic energy of the periodic datum is finite. -/
theorem conservation_datum_energy {d : ℝ} (hd : 0 < d) :
    ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 * datum d z.1 z.2) ∂phase < ⊤ := by
  set G : Vel × Vel → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (bracket z.2 ^ 2 * BoltzmannBlowup.datum κ d z.1 z.2)
  have hGm : Measurable G := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold BoltzmannBlowup.datum width profile bracket; fun_prop
  have hpt : ∀ z : Vel × Vel, ENNReal.ofReal (bracket z.2 ^ 2 * datum d z.1 z.2) =
      ∑' k : Lattice, G (z.1 - lat k, z.2) := by
    intro z
    have hs : Summable fun k : Lattice => bracket z.2 ^ 2 *
        (d * B z.2 * Real.exp (-(A z.2 * ‖z.1 + z.2 - lat k‖ ^ 2))) :=
      ((theta_summable (A_pos z.2) (z.1 + z.2)).mul_left (bracket z.2 ^ 2 * (d * B z.2))).congr
        (fun k => by ring)
    rw [datum, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg hd.le (B_pos _).le) (Real.exp_pos _).le)) hs]
    congr 1; funext k
    simp only [G, BoltzmannBlowup.datum, B, A, D]
    congr 5
    abel_nf
  simp_rw [hpt]
  rw [conservation_lintegral_phase_unfold hGm]
  refine lt_of_le_of_lt (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
    (initial_moments_integrable κ hd).lintegral_lt_top
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
    (BoltzmannBlowup.datum_pos hd κ _ _).le

/-! ### The Picard iterates and the limit -/

/-- The kinetic energy `∬ V² g(t)` over `𝕋³ × ℝ³`. -/
def conservationEnergy (g : Gas) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 * g t z.1 z.2) ∂phase

/-- The kinetic energy of the datum. -/
def conservationE0 (d : ℝ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 * datum d z.1 z.2) ∂phase

/-- The Picard iterates stay in the `2dW` ball. -/
private theorem conservation_iter_ball {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (n : ℕ) :
    WBall W (2 * d) (slabIter d n) := by
  induction n with
  | zero =>
    refine ⟨measurable_const, fun t x v => ?_⟩
    show (0 : ℝ) ∈ Icc 0 (2 * d * W t x v)
    exact ⟨le_rfl, by have := W_pos t x v; positivity⟩
  | succ n ih =>
    exact slabMap_ball W_lineWeight₀ Cρ₀_nonneg Cg₀_nonneg (datum_continuous d)
      (fun x v => ⟨(datum_pos hd x v).le, datum_le_W hd.le x v⟩) hd (small_of_le hds) _ ih

/-- The Picard iterates are periodic. -/
private theorem conservation_iter_periodic (d : ℝ) (n : ℕ) : Periodic (slabIter d n) := by
  induction n with
  | zero => intro t x v k; rfl
  | succ n ih => exact slabMap_periodic (fun x v k => datum_periodic d x v k) ih

/-- Dropping the damping in the positive map. -/
private theorem conservation_iter_pointwise {d : ℝ} (hd : 0 < d) {f : Gas} (hf : WBall W (2 * d) f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    ENNReal.ofReal (bracket v ^ 2 * slabMap (datum d) f t x v) ≤
      ENNReal.ofReal (bracket v ^ 2 * datum d (x - t • v) v) +
      ∫⁻ u in Icc 0 t, ENNReal.ofReal (bracket v ^ 2 * gain κ f f u (flight t u x v) v) := by
  rw [slabMap_eq _ _ ht]
  have hA1 := hf.attenuation_le_one 0 t x v
  have ha0 := (datum_pos hd (x - t • v) v).le
  have hV := sq_nonneg (bracket v)
  have hgn : ∀ u, 0 ≤ gain κ f f u (flight t u x v) v := fun u =>
    gain_nonneg κ v (fun w => (hf.2 _ _ w).1) (fun w => (hf.2 _ _ w).1)
  rw [mul_add]
  refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ha0 hA1) hV
  · rw [integratedGain, ← integral_const_mul]
    refine (conservation_ofReal_integral_le fun u => mul_nonneg hV
      (mul_nonneg (attenuation_pos _ _ _ _ _ _).le (hgn u))).trans
      (lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hgn u) (hf.attenuation_le_one u t x v)) hV

private theorem conservation_ae_ne_one : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by
  simp [ae_iff]

private theorem conservation_K_measurable : Measurable K := by
  unfold K; fun_prop

/-- One step of the energy recursion: `E_{n+1}(t) ≤ E(0) + 6 d C sup E_n`. -/
theorem conservation_iter_step {d : ℝ} (hd : 0 < d) {f : Gas} (hf : WBall W (2 * d) f)
    (hper : Periodic f) {M : ℝ≥0∞} (hM : ∀ s ∈ Icc (0 : ℝ) 2, conservationEnergy f s ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    conservationEnergy (slabMap (datum d) f) t ≤
      conservationE0 d + ENNReal.ofReal (3 * (2 * d * conservationCd)) * M := by
  have hV : Measurable fun v : Vel => bracket v ^ 2 := conservation_invariant_sq.measurable
  have hgm := BoltzmannBlowup.gain_measurable κ hf.1 hf.1
  let F : ℝ × Vel × Vel → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (bracket p.2.2 ^ 2 * gain κ f f p.1 p.2.1 p.2.2)
  have hF : Measurable F :=
    ((hV.comp (by fun_prop : Measurable fun p : ℝ × Vel × Vel => p.2.2)).mul hgm).ennreal_ofReal
  have hFp : ∀ u x v (k : Lattice), F (u, x + lat k, v) = F (u, x, v) := fun u x v k => by
    simp only [F, conservation_gain_periodic hper]
  have hD : Measurable fun z : Vel × Vel => ENNReal.ofReal (bracket z.2 ^ 2 * datum d z.1 z.2) :=
    ((hV.comp measurable_snd).mul (datum_continuous d).measurable).ennreal_ofReal
  have hDp : ∀ x v (k : Lattice), ENNReal.ofReal (bracket (x + lat k, v).2 ^ 2 *
      datum d (x + lat k, v).1 (x + lat k, v).2) =
      ENNReal.ofReal (bracket (x, v).2 ^ 2 * datum d (x, v).1 (x, v).2) := fun x v k => by
    simp only [datum_periodic]
  have hdm : Measurable fun z : Vel × Vel =>
      ENNReal.ofReal (bracket z.2 ^ 2 * datum d (z.1 - t • z.2) z.2) :=
    hD.comp (show Measurable fun z : Vel × Vel => (z.1 - t • z.2, z.2) by fun_prop)
  calc conservationEnergy (slabMap (datum d) f) t
      ≤ ∫⁻ z, (ENNReal.ofReal (bracket z.2 ^ 2 * datum d (z.1 - t • z.2) z.2) +
          ∫⁻ u in Icc 0 t, F (u, z.1 + (u - t) • z.2, z.2)) ∂phase := by
        refine lintegral_mono fun z => (conservation_iter_pointwise hd hf ht z.1 z.2).trans_eq ?_
        congr 1
        refine lintegral_congr fun u => ?_
        simp only [F, flight]
        congr 4
        module
    _ = conservationE0 d + ∫⁻ u in Icc 0 t, ∫⁻ z, F (u, z) ∂phase := by
        rw [lintegral_add_left hdm, conservation_lintegral_phase_line hF hFp]
        congr 1
        have := conservation_lintegral_phase_shear hD hDp (-t)
        simpa only [conservationE0, neg_smul, ← sub_eq_add_neg] using this
    _ ≤ conservationE0 d + ∫⁻ u in Icc 0 t, ENNReal.ofReal (2 * d * conservationCd * K u) * M := by
        refine add_le_add le_rfl (lintegral_mono_ae ?_)
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae conservation_ae_ne_one]
          with u hu hu1
        have hu2 : u ∈ Icc (0 : ℝ) 2 := ⟨hu.1, hu.2.trans ht.2⟩
        have hb : ∀ y w, 0 ≤ f u y w ∧ f u y w ≤ 2 * d * W u y w := fun y w => hf.2 u y w
        calc ∫⁻ z, F (u, z) ∂phase
            = ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 * (f u z.1 z.2 * loss κ f u z.1 z.2)) ∂phase :=
              conservation_phase_balance conservation_invariant_sq hf.1 hd.le hu2 hu1 hb
          _ ≤ ENNReal.ofReal (2 * d * conservationCd * K u) * conservationEnergy f u :=
              conservation_phase_loss_le (fun v => sq_nonneg _) hd.le hu2 hu1 hb
          _ ≤ ENNReal.ofReal (2 * d * conservationCd * K u) * M := by gcongr; exact hM u hu2
    _ = conservationE0 d + (∫⁻ u in Icc 0 t, ENNReal.ofReal (2 * d * conservationCd * K u)) * M := by
        rw [lintegral_mul_const (f := fun u => ENNReal.ofReal (2 * d * conservationCd * K u)) _
          (conservation_K_measurable.const_mul _).ennreal_ofReal]
    _ ≤ conservationE0 d + ENNReal.ofReal (3 * (2 * d * conservationCd)) * M := by
        gcongr
        exact conservation_lintegral_K_le ht (by have := conservationCd_pos; positivity)

/-- The energies of the Picard iterates are at most twice the initial energy. -/
theorem conservation_iter_energy {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (hsm : 12 * d * conservationCd ≤ 1)
    (n : ℕ) : ∀ t ∈ Icc (0 : ℝ) 2, conservationEnergy (slabIter d n) t ≤ 2 * conservationE0 d := by
  induction n with
  | zero =>
    intro t ht
    have : conservationEnergy (slabIter d 0) t = 0 := by
      simp [conservationEnergy, slabIter, picard]
    rw [this]; exact bot_le
  | succ n ih =>
    intro t ht
    refine (conservation_iter_step hd (conservation_iter_ball hd hds n) (conservation_iter_periodic d n) ih ht).trans ?_
    have hc : ENNReal.ofReal (3 * (2 * d * conservationCd)) * 2 ≤ 1 := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by have := conservationCd_pos; positivity),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc conservationE0 d + ENNReal.ofReal (3 * (2 * d * conservationCd)) * (2 * conservationE0 d)
        = conservationE0 d + ENNReal.ofReal (3 * (2 * d * conservationCd)) * 2 * conservationE0 d := by ring
      _ ≤ conservationE0 d + 1 * conservationE0 d := by gcongr
      _ = 2 * conservationE0 d := by rw [one_mul, two_mul]

/-- Fatou's lemma: the energy of the slab solution is at most twice the initial energy. -/
theorem conservation_sol_energy {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (hsm : 12 * d * conservationCd ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) : conservationEnergy (slabSol d) t ≤ 2 * conservationE0 d := by
  obtain ⟨-, -, hlim, -⟩ := slabSol_spec hd hds
  have hm : ∀ n, Measurable fun z : Vel × Vel =>
      ENNReal.ofReal (bracket z.2 ^ 2 * slabIter d n t z.1 z.2) := fun n =>
    ((conservation_invariant_sq.measurable.comp measurable_snd).mul ((conservation_iter_ball hd hds n).1.comp
      (show Measurable fun z : Vel × Vel => (t, z.1, z.2) by fun_prop))).ennreal_ofReal
  calc conservationEnergy (slabSol d) t
      = ∫⁻ z, liminf (fun n => ENNReal.ofReal (bracket z.2 ^ 2 * slabIter d n t z.1 z.2))
          atTop ∂phase := by
        refine lintegral_congr fun z => ?_
        exact (((ENNReal.continuous_ofReal.tendsto _).comp
          ((hlim t z.1 z.2).const_mul _)).liminf_eq).symm
    _ ≤ liminf (fun n => conservationEnergy (slabIter d n) t) atTop := lintegral_liminf_le hm
    _ ≤ 2 * conservationE0 d := liminf_le_of_frequently_le'
        (Frequently.of_forall fun n => conservation_iter_energy hd hds hsm n t ht)

end BoltzmannBlowup.Torus
