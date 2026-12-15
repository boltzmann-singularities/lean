module

public import BoltzmannBlowup.Torus.Global.LocalCore
public import BoltzmannBlowup.Torus.Conservation.Laws

/-!
# Conservation after time two

Conservation persists after time two by the local arguments, as stated in
§5.1 (`sec:global`). A Borel periodic gas `L` on `[t₀, T]` with `t₀ ≥ 2`,
dominated by `c W`, mild on every free line from `t₀` and with bounded kinetic
energy (`LocalRescaledLate`) conserves every non-negative collision invariant
below `2 V²` (`LocalRescaledLate.conserve`). The proof is that of
`conservation_sol_conserve` (`Conservation.Laws`): the integrated equation is
integrated over phase space with the free shear on the torus and the balance
of gain and loss. After time two the density and the gain of `W` are bounded
uniformly (`localSol_density_late`, `localSol_gain_late`), so there is no
exceptional time. Both collision terms are integrable against `V²` in time and
phase space (`LocalRescaledLate.energyIntegrable`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The hypotheses of the conservation argument after time two. -/
structure LocalRescaledLate (L : Gas) (t₀ T c : ℝ) : Prop where
  /-- Joint measurability. -/
  borel : BorelGas L
  /-- Periodicity in position. -/
  periodic : Periodic L
  /-- The initial time is at least two. -/
  ht₀ : 2 ≤ t₀
  /-- The time interval is nonempty. -/
  hT : t₀ ≤ T
  /-- Nonnegative amplitude. -/
  hc : 0 ≤ c
  /-- Domination by the weight. -/
  bound : ∀ t ∈ Icc t₀ T, ∀ x v, 0 ≤ L t x v ∧ L t x v ≤ c * W t x v
  /-- The mild equation on every free line. -/
  lines : ∀ z, MildLineFrom t₀ T L z
  /-- Bounded kinetic energy. -/
  energy : ∃ E : ℝ≥0∞, E < ⊤ ∧ ∀ t ∈ Icc t₀ T, conservationEnergy L t ≤ E

private theorem localLate_integrable_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hm : Measurable h) (hn : ∀ a, 0 ≤ h a)
    (hb : ∫⁻ a, ENNReal.ofReal (h a) ∂μ < ⊤) : Integrable h μ := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change ∫⁻ a, ‖h a‖ₑ ∂μ < ⊤
  simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hn _)]
  exact hb

private theorem localLate_V_measurable : Measurable fun v : Vel => bracket v ^ 2 :=
  conservation_invariant_sq.measurable

private theorem localLate_slice_meas {g : Gas} (hgB : BorelGas g) (s : ℝ) (y : Vel) :
    Measurable (g s y) :=
  hgB.comp (show Measurable (fun w : Vel => (s, y, w)) by fun_prop)

/-- After time two the weighted phase-space integrals of gain and loss coincide on a slice
dominated by `c W`. -/
theorem localRescaled_phase_balance {g : Gas} {c s : ℝ} {φ : Vel → ℝ} (hφ : ConservationInvariant φ)
    (hgB : BorelGas g) (hc : 0 ≤ c) (hs : 2 ≤ s)
    (hb : ∀ y w, 0 ≤ g s y w ∧ g s y w ≤ c * W s y w) :
    ∫⁻ z, ENNReal.ofReal (φ z.2 * gain κ g g s z.1 z.2) ∂phase =
      ∫⁻ z, ENNReal.ofReal (φ z.2 * (g s z.1 z.2 * loss κ g s z.1 z.2)) ∂phase := by
  obtain ⟨Cd, -, hden⟩ := localSol_density_late
  obtain ⟨Cg, -, hgain⟩ := localSol_gain_late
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
  have hsb := fun v => localSol_slice_bounds hden hgain (localLate_slice_meas hgB s y) hc hs
    (fun u => hb y u) v
  exact collision_balance κ g s y φ (localLate_slice_meas hgB s y) (fun w => (hb y w).1)
    hφ.measurable hφ.nonneg hφ.invariant (fun v => (hsb v).2.1)
    (fun v => by simpa only [kappa_rpow, one_mul] using (hsb v).1.1)

/-- After time two the weighted phase-space integral of the loss on a slice dominated by
`c W` is at most `c C_d` times the moment. -/
theorem localRescaled_phase_loss_le {g : Gas} {c s Cd : ℝ} {φ : Vel → ℝ} (hφ : ∀ v, 0 ≤ φ v)
    (hgB : BorelGas g) (hc : 0 ≤ c) (hCd : 0 ≤ Cd) (hs : 2 ≤ s)
    (hden : ∀ t : ℝ, 2 ≤ t → ∀ x : Vel, ∫⁻ w, ENNReal.ofReal (W t x w) ≤ ENNReal.ofReal Cd)
    (hb : ∀ y w, 0 ≤ g s y w ∧ g s y w ≤ c * W s y w) :
    ∫⁻ z, ENNReal.ofReal (φ z.2 * (g s z.1 z.2 * loss κ g s z.1 z.2)) ∂phase ≤
      ENNReal.ofReal (c * Cd) * ∫⁻ z, ENNReal.ofReal (φ z.2 * g s z.1 z.2) ∂phase := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  have hl : ENNReal.ofReal (loss κ g s z.1 z.2) ≤ ENNReal.ofReal (c * Cd) := by
    rw [loss_kappa]
    exact (conservation_ofReal_integral_le fun w => (hb z.1 w).1).trans
      (localSol_density_of_le hgB hc hCd hs hden z.1 (fun v => hb z.1 v)).2
  rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.ofReal_mul
    (mul_nonneg (hφ _) (hb z.1 z.2).1)]
  exact mul_le_mul' le_rfl hl

namespace LocalRescaledLate

variable {L : Gas} {t₀ T c : ℝ}

private theorem two_le (hL : LocalRescaledLate L t₀ T c) {s : ℝ} (hs : s ∈ Icc t₀ T) : 2 ≤ s :=
  hL.ht₀.trans hs.1

private theorem gain_nonneg' (hL : LocalRescaledLate L t₀ T c) {s : ℝ} (hs : s ∈ Icc t₀ T) (x v : Vel) :
    0 ≤ gain κ L L s x v :=
  gain_nonneg κ v (fun w => (hL.bound s hs x w).1) (fun w => (hL.bound s hs x w).1)

private theorem lossTerm_nonneg (hL : LocalRescaledLate L t₀ T c) {s : ℝ} (hs : s ∈ Icc t₀ T)
    (x v : Vel) : 0 ≤ L s x v * loss κ L s x v := by
  refine mul_nonneg (hL.bound s hs x v).1 ?_
  rw [loss_kappa]; exact integral_nonneg fun w => (hL.bound s hs x w).1

private theorem gain_borel (hL : LocalRescaledLate L t₀ T c) : BorelGas (gain κ L L) :=
  BoltzmannBlowup.gain_measurable κ hL.borel hL.borel

private theorem lossTerm_borel (hL : LocalRescaledLate L t₀ T c) :
    BorelGas (fun s x v => L s x v * loss κ L s x v) :=
  hL.borel.mul (loss_measurable κ hL.borel)

/-- The weighted loss is finite in time and phase space, for any weight below `2 V²`. -/
private theorem phi_loss_lt_top (hL : LocalRescaledLate L t₀ T c) {φ : Vel → ℝ} (hφ0 : ∀ v, 0 ≤ φ v)
    (hφ2 : ∀ v, φ v ≤ 2 * bracket v ^ 2) :
    ∫⁻ u in Icc t₀ T, ∫⁻ z, ENNReal.ofReal (φ z.2 *
      (L u z.1 z.2 * loss κ L u z.1 z.2)) ∂phase < ⊤ := by
  obtain ⟨Cd, hCd, hden⟩ := localSol_density_late
  obtain ⟨E, hE, hEb⟩ := hL.energy
  calc _ ≤ ∫⁻ u in Icc t₀ T, ENNReal.ofReal (c * Cd) * (ENNReal.ofReal 2 * E) := by
        refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
        refine (localRescaled_phase_loss_le hφ0 hL.borel hL.hc hCd.le (hL.two_le hu) hden
          (hL.bound u hu)).trans ?_
        gcongr
        refine le_trans ?_ (mul_le_mul' le_rfl (hEb u hu))
        rw [conservationEnergy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right (hφ2 z.2) (hL.bound u hu z.1 z.2).1
        linarith
    _ = ENNReal.ofReal (c * Cd) * (ENNReal.ofReal 2 * E) * volume (Icc t₀ T) :=
        setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)) measure_Icc_lt_top

/-- Both weighted collision terms are finite in time and phase space. -/
private theorem total_lt_top (hL : LocalRescaledLate L t₀ T c) :
    ∫⁻ u in Icc t₀ T, ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
      (gain κ L L u z.1 z.2 + L u z.1 z.2 * loss κ L u z.1 z.2)) ∂phase < ⊤ := by
  set Lf : ℝ → ℝ≥0∞ := fun u => ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
    (L u z.1 z.2 * loss κ L u z.1 z.2)) ∂phase
  calc _ ≤ ∫⁻ u in Icc t₀ T, (∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
          gain κ L L u z.1 z.2) ∂phase + Lf u) := by
        refine lintegral_mono fun u => ?_
        have hm : Measurable fun z : Vel × Vel =>
            ENNReal.ofReal (bracket z.2 ^ 2 * gain κ L L u z.1 z.2) :=
          ((localLate_V_measurable.comp measurable_snd).mul (hL.gain_borel.comp
            (show Measurable fun z : Vel × Vel => (u, z.1, z.2) by fun_prop))).ennreal_ofReal
        rw [← lintegral_add_left hm]
        exact lintegral_mono fun z => by rw [mul_add]; exact ENNReal.ofReal_add_le
    _ = ∫⁻ u in Icc t₀ T, 2 * Lf u := by
        refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
        rw [localRescaled_phase_balance conservation_invariant_sq hL.borel hL.hc (hL.two_le hu) (hL.bound u hu),
          two_mul]
    _ = 2 * ∫⁻ u in Icc t₀ T, Lf u := lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) (hL.phi_loss_lt_top (fun v => sq_nonneg _)
        (fun v => by nlinarith [sq_nonneg (bracket v)]))

/-- Both collision terms are integrable against `V²` in time and phase space. -/
theorem energyIntegrable (hL : LocalRescaledLate L t₀ T c) :
    Integrable (fun p : ℝ × Vel × Vel => bracket p.2.2 ^ 2 *
      (gain κ L L p.1 p.2.1 p.2.2 + L p.1 p.2.1 p.2.2 * loss κ L p.1 p.2.1 p.2.2))
      ((volume.restrict (Icc t₀ T)).prod phase) := by
  have hm : Measurable (fun p : ℝ × Vel × Vel => bracket p.2.2 ^ 2 *
      (gain κ L L p.1 p.2.1 p.2.2 + L p.1 p.2.1 p.2.2 * loss κ L p.1 p.2.1 p.2.2)) :=
    (localLate_V_measurable.comp (by fun_prop)).mul (hL.gain_borel.add hL.lossTerm_borel)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change ∫⁻ p, ‖_‖ₑ ∂_ < ⊤
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc fun u hu =>
    lintegral_mono fun z => ?_) hL.total_lt_top
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
    (add_nonneg (hL.gain_nonneg' hu _ _) (hL.lossTerm_nonneg hu _ _)))]

/-- The weighted accumulated source along free lines, as a time-phase integral. -/
private theorem line_lintegral {q : Gas} (hq : BorelGas q) (hqp : Periodic q)
    (hq0 : ∀ s ∈ Icc t₀ T, ∀ x v, 0 ≤ q s x v) {φ : Vel → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ v, 0 ≤ φ v)
    (hli : ∀ z : Vel × Vel, IntegrableOn (fun s => q s (z.1 + s • z.2) z.2) (Icc t₀ T))
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ∫⁻ z, ENNReal.ofReal (φ z.2 * ∫ s in Icc t₀ t, q s (z.1 + s • z.2) z.2) ∂phase =
      ∫⁻ u in Icc t₀ t, ∫⁻ z, ENNReal.ofReal (φ z.2 * q u z.1 z.2) ∂phase := by
  let F : ℝ × Vel × Vel → ℝ≥0∞ := fun p => ENNReal.ofReal (φ p.2.2 * q p.1 p.2.1 p.2.2)
  have hF : Measurable F := ((hφ.comp (by fun_prop)).mul hq).ennreal_ofReal
  have hFp : ∀ u x v (k : Lattice), F (u, x + lat k, v) = F (u, x, v) := fun u x v k => by
    simp only [F, hqp u x v k]
  have := conservation_lintegral_phase_line hF hFp (Icc t₀ t) 0
  simp only [F, sub_zero] at this
  rw [← this]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (hφ0 _), ofReal_integral_eq_lintegral_ofReal
    ((hli z).mono_set (Icc_subset_Icc le_rfl ht.2)) ?_,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · exact lintegral_congr fun s => (ENNReal.ofReal_mul (hφ0 _)).symm
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hq0 s ⟨hs.1, hs.2.trans ht.2⟩ _ _

private theorem line_measurable {q : Gas} (hq : BorelGas q) {φ : Vel → ℝ}
    (hφ : Measurable φ) (I : Set ℝ) :
    Measurable fun z : Vel × Vel => φ z.2 * ∫ s in I, q s (z.1 + s • z.2) z.2 := by
  have hm : Measurable (fun p : (Vel × Vel) × ℝ => q p.2 (p.1.1 + p.2 • p.1.2) p.1.2) :=
    hq.comp (show Measurable fun p : (Vel × Vel) × ℝ => (p.2, p.1.1 + p.2 • p.1.2, p.1.2) by
      fun_prop)
  exact (hφ.comp measurable_snd).mul
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict I)).measurable

/-- A nonnegative collision invariant below `2 V²` is conserved on `[t₀, T]`. -/
theorem conserve (hL : LocalRescaledLate L t₀ T c) {φ : Vel → ℝ} (hφ : ConservationInvariant φ)
    (hφ2 : ∀ v, φ v ≤ 2 * bracket v ^ 2) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    Integrable (fun z : Vel × Vel => φ z.2 * L t z.1 z.2) phase ∧
      ∫ z, φ z.2 * L t z.1 z.2 ∂phase = ∫ z, φ z.2 * L t₀ z.1 z.2 ∂phase := by
  have hB := hL.borel
  have hper := hL.periodic
  have hline := hL.lines
  have ht₀T : t₀ ∈ Icc t₀ T := ⟨le_rfl, hL.hT⟩
  have hsub : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc le_rfl ht.2
  let a : Vel × Vel → ℝ := fun z => φ z.2 * L t₀ (z.1 + t₀ • z.2) z.2
  let b : Vel × Vel → ℝ := fun z =>
    φ z.2 * ∫ s in Icc t₀ t, gain κ L L s (z.1 + s • z.2) z.2
  let c' : Vel × Vel → ℝ := fun z => φ z.2 * ∫ s in Icc t₀ t,
    (fun s x v => L s x v * loss κ L s x v) s (z.1 + s • z.2) z.2
  have heq : ∀ z : Vel × Vel, φ z.2 * L t (z.1 + t • z.2) z.2 = a z + b z - c' z := by
    intro z
    rw [(hline z).equation t ht]
    simp only [a, b, c', collisionRhs]
    rw [integral_sub ((hline z).gain_time.mono_set hsub) ((hline z).loss_time.mono_set hsub)]
    ring
  have hqG : Periodic (gain κ L L) := fun s x v k => conservation_gain_periodic hper s x v k
  have hqL : Periodic (fun s x v => L s x v * loss κ L s x v) :=
    fun s x v k => by simp only [hper s x v k, conservation_loss_periodic hper s x v k]
  have hbL : ∫⁻ z, ENNReal.ofReal (b z) ∂phase = ∫⁻ u in Icc t₀ t, ∫⁻ z,
      ENNReal.ofReal (φ z.2 * gain κ L L u z.1 z.2) ∂phase :=
    line_lintegral hL.gain_borel hqG (fun s hs x v => hL.gain_nonneg' hs x v)
      hφ.measurable hφ.nonneg (fun z => (hline z).gain_time) ht
  have hcL : ∫⁻ z, ENNReal.ofReal (c' z) ∂phase = ∫⁻ u in Icc t₀ t, ∫⁻ z,
      ENNReal.ofReal (φ z.2 * (L u z.1 z.2 * loss κ L u z.1 z.2)) ∂phase :=
    line_lintegral hL.lossTerm_borel hqL (fun s hs x v => hL.lossTerm_nonneg hs x v)
      hφ.measurable hφ.nonneg (fun z => (hline z).loss_time) ht
  have hbal : ∫⁻ u in Icc t₀ t, ∫⁻ z, ENNReal.ofReal (φ z.2 * gain κ L L u z.1 z.2) ∂phase =
      ∫⁻ u in Icc t₀ t, ∫⁻ z, ENNReal.ofReal (φ z.2 *
        (L u z.1 z.2 * loss κ L u z.1 z.2)) ∂phase :=
    setLIntegral_congr_fun measurableSet_Icc fun u hu =>
      localRescaled_phase_balance hφ hB hL.hc (hL.two_le (hsub hu)) (hL.bound u (hsub hu))
  have hfin : ∫⁻ u in Icc t₀ t, ∫⁻ z, ENNReal.ofReal (φ z.2 *
      (L u z.1 z.2 * loss κ L u z.1 z.2)) ∂phase < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set hsub) (hL.phi_loss_lt_top hφ.nonneg hφ2)
  have hb0 : ∀ z, 0 ≤ b z := fun z => mul_nonneg (hφ.nonneg _)
    (setIntegral_nonneg measurableSet_Icc fun s hs => hL.gain_nonneg' (hsub hs) _ _)
  have hc0 : ∀ z, 0 ≤ c' z := fun z => mul_nonneg (hφ.nonneg _)
    (setIntegral_nonneg measurableSet_Icc fun s hs => hL.lossTerm_nonneg (hsub hs) _ _)
  -- the initial moment
  let F₀ : Vel × Vel → ℝ := fun z => φ z.2 * L t₀ z.1 z.2
  have hF₀m : Measurable F₀ := (hφ.measurable.comp measurable_snd).mul
    (hB.comp (show Measurable fun z : Vel × Vel => (t₀, z.1, z.2) by fun_prop))
  have hF₀p : ∀ x v (k : Lattice), F₀ (x + lat k, v) = F₀ (x, v) := fun x v k => by
    simp only [F₀, hper t₀ x v k]
  have hF₀ : Integrable F₀ phase := by
    obtain ⟨E, hE, hEb⟩ := hL.energy
    refine localLate_integrable_of_lintegral hF₀m (fun z => mul_nonneg (hφ.nonneg _)
      (hL.bound t₀ ht₀T z.1 z.2).1) ?_
    calc _ ≤ ∫⁻ z, ENNReal.ofReal 2 * ENNReal.ofReal (bracket z.2 ^ 2 * L t₀ z.1 z.2)
          ∂phase := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul zero_le_two]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_right (hφ2 z.2) (hL.bound t₀ ht₀T z.1 z.2).1
          simp only [F₀]
          linarith
      _ = ENNReal.ofReal 2 * conservationEnergy L t₀ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hEb t₀ ht₀T).trans_lt hE)
  have ha : Integrable a phase := (conservation_integrable_phase_shear_iff hF₀m hF₀p t₀).mpr hF₀
  have hai : ∫ z, a z ∂phase = ∫ z, F₀ z ∂phase := conservation_integral_phase_shear hF₀m hF₀p t₀
  have hb : Integrable b phase :=
    localLate_integrable_of_lintegral (line_measurable hL.gain_borel hφ.measurable _)
      hb0 (by rw [hbL, hbal]; exact hfin)
  have hc : Integrable c' phase :=
    localLate_integrable_of_lintegral (line_measurable hL.lossTerm_borel hφ.measurable _)
      hc0 (by rw [hcL]; exact hfin)
  have hbc : ∫ z, b z ∂phase = ∫ z, c' z ∂phase := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hb0) hb.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hc0) hc.aestronglyMeasurable, hbL, hcL, hbal]
  let F : Vel × Vel → ℝ := fun z => φ z.2 * L t z.1 z.2
  have hFm : Measurable F := (hφ.measurable.comp measurable_snd).mul
    (hB.comp (show Measurable fun z : Vel × Vel => (t, z.1, z.2) by fun_prop))
  have hFp : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v) := fun x v k => by
    simp only [F, hper t x v k]
  have hFs : (fun z : Vel × Vel => F (z.1 + t • z.2, z.2)) = fun z => a z + b z - c' z :=
    funext heq
  constructor
  · change Integrable F phase
    rw [← conservation_integrable_phase_shear_iff hFm hFp t, hFs]
    exact (ha.add hb).sub hc
  · change ∫ z, F z ∂phase = ∫ z, F₀ z ∂phase
    rw [← conservation_integral_phase_shear hFm hFp t, hFs,
      integral_sub (f := fun z => a z + b z) (ha.add hb) hc,
      integral_add ha hb, hbc, hai]
    ring


private theorem keep_sub (hL : LocalRescaledLate L t₀ T c) {t : ℝ} {φ₁ φ₂ ψ : Vel → ℝ}
    (hψ : ∀ v, ψ v = φ₁ v - φ₂ v)
    (h₁ : ∀ s ∈ Icc t₀ T, Integrable (fun z : Vel × Vel => φ₁ z.2 * L s z.1 z.2) phase ∧
      ∫ z, φ₁ z.2 * L s z.1 z.2 ∂phase = ∫ z, φ₁ z.2 * L t₀ z.1 z.2 ∂phase)
    (h₂ : ∀ s ∈ Icc t₀ T, Integrable (fun z : Vel × Vel => φ₂ z.2 * L s z.1 z.2) phase ∧
      ∫ z, φ₂ z.2 * L s z.1 z.2 ∂phase = ∫ z, φ₂ z.2 * L t₀ z.1 z.2 ∂phase)
    {d : ℝ} (h0 : ConservesMoment d L t₀ ψ) (ht : t ∈ Icc t₀ T) :
    ConservesMoment d L t ψ := by
  have ht₀ : t₀ ∈ Icc t₀ T := ⟨le_rfl, hL.hT⟩
  have e (s : ℝ) (hs : s ∈ Icc t₀ T) : ∫ z, ψ z.2 * L s z.1 z.2 ∂phase =
      (∫ z, φ₁ z.2 * L s z.1 z.2 ∂phase) - ∫ z, φ₂ z.2 * L s z.1 z.2 ∂phase := by
    rw [← integral_sub (h₁ s hs).1 (h₂ s hs).1]
    congr 1; funext z; rw [hψ]; ring
  refine ⟨((h₁ t ht).1.sub (h₂ t ht).1).congr (ae_of_all _ fun z => ?_), ?_⟩
  · simp only [Pi.sub_apply, hψ]; ring
  · rw [← h0.2, e t ht, e t₀ ht₀, (h₁ t ht).2, (h₂ t ht).2]

private theorem abs_coord_le (v : Vel) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at this

private theorem invariant_one : ConservationInvariant (fun _ => 1) where
  measurable := measurable_const
  nonneg := fun _ => zero_le_one
  invariant := fun _ _ _ _ => rfl

private theorem invariant_coord (i : Fin 3) :
    ConservationInvariant (fun v => bracket v ^ 2 + v i) where
  measurable := localLate_V_measurable.add (by fun_prop)
  nonneg := fun v => by
    have h := abs_coord_le v i
    rw [bracket_sq]
    nlinarith [neg_abs_le (v i), norm_nonneg v, sq_nonneg (‖v‖ - 1)]
  invariant := fun v w σ hσ => by
    have hm : postV v w σ i + postW v w σ i = v i + w i := by
      have := congrArg (fun u : Vel => u i) (collision_momentum v w σ)
      exact this
    have he := conservation_invariant_sq.invariant v w σ hσ
    linarith

private theorem one_le' (v : Vel) : (1 : ℝ) ≤ 2 * bracket v ^ 2 := by
  rw [bracket_sq]; nlinarith [sq_nonneg ‖v‖]

private theorem coord_le (i : Fin 3) (v : Vel) : bracket v ^ 2 + v i ≤ 2 * bracket v ^ 2 := by
  have h := abs_coord_le v i
  rw [bracket_sq]
  nlinarith [le_abs_self (v i), norm_nonneg v, sq_nonneg (‖v‖ - 1)]

/-- Mass, momentum and energy are conserved on `[t₀, T]` when their values at `t₀` are those of
the datum. -/
theorem conserved (hL : LocalRescaledLate L t₀ T c) {d : ℝ} (h0 : Conserved d L t₀) {t : ℝ}
    (ht : t ∈ Icc t₀ T) : Conserved d L t := by
  have hV := fun s (hs : s ∈ Icc t₀ T) => hL.conserve conservation_invariant_sq
    (fun v => by nlinarith [sq_nonneg (bracket v)]) hs
  have h1 := fun s (hs : s ∈ Icc t₀ T) => hL.conserve invariant_one one_le' hs
  have hone : ConservesMoment d L t (fun _ => 1) := by
    refine ⟨(h1 t ht).1, ?_⟩
    rw [(h1 t ht).2]; exact h0.1.2
  refine ⟨hone, fun i => ?_, ?_⟩
  · exact hL.keep_sub (φ₁ := fun v => bracket v ^ 2 + v i) (φ₂ := fun v => bracket v ^ 2)
      (fun v => by ring)
      (fun s hs => hL.conserve (invariant_coord i) (coord_le i) hs) hV (h0.2.1 i) ht
  · exact hL.keep_sub (φ₁ := fun v => bracket v ^ 2) (φ₂ := fun _ => 1)
      (fun v => by rw [bracket_sq]; ring) hV h1 h0.2.2 ht

end LocalRescaledLate

end BoltzmannBlowup.Torus
