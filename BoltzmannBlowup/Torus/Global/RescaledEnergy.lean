module

public import BoltzmannBlowup.Torus.Global.RescaledBase
public import BoltzmannBlowup.Torus.Global.RescaledConservation

/-!
# The kinetic energy of the local solution

For the local extension of §5.1 (`sec:global`). The unscaled Picard iterates
`localRescaledIter t₀ l f₀ n` of the local problem are periodic, dominated by
`2 A ε W` and converge to `localSolution t₀ l f₀`. Dropping the damping and
changing variables `s = t₀ + l u` in time, their energies satisfy
`sup E_{n+1} ≤ E(f₀) + 4 l A ε C_d sup E_n`, as in `conservation_iter_step`
(`Conservation.Energy`). Hence `sup E_n ≤ 2 E(f₀)` for small `l`, and the
energy of the local solution is bounded by Fatou's lemma
(`LocalSolSetup.localRescaled_energy`). The local solution then satisfies the
hypotheses `LocalRescaledLate` of the conservation argument after time two
(`LocalSolSetup.localRescaled_late`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The unscaled Picard iterates of the local problem. -/
private def localRescaledIter (t₀ l : ℝ) (f₀ : Vel → Vel → ℝ) (n : ℕ) : Gas := fun t x v =>
  l⁻¹ * picard (slabMap (localSolDatum l f₀)) n ((t - t₀) / l) (l⁻¹ • x) v

/-- The kinetic energy `∬ V² f₀` of a datum. -/
def localRescaledE0 (f₀ : Vel → Vel → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 * f₀ z.1 z.2) ∂phase

/-- The change of variables `s = t₀ + l u` in a time integral. -/
private theorem localRescaled_lintegral_rescale {t₀ l σ : ℝ} (hl : 0 < l) (G : ℝ → ℝ≥0∞) :
    ∫⁻ s in Icc t₀ (t₀ + l * σ), G s = ∫⁻ u in Icc 0 σ, ENNReal.ofReal l * G (t₀ + l * u) := by
  have himg : (fun u => t₀ + l * u) '' Icc 0 σ = Icc t₀ (t₀ + l * σ) := by
    ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    · intro hs
      refine ⟨(s - t₀) / l, ⟨div_nonneg (by linarith [hs.1]) hl.le,
        (div_le_iff₀ hl).mpr (by linarith [hs.2])⟩, ?_⟩
      field_simp
      ring
  have hd : ∀ u ∈ Icc (0 : ℝ) σ, HasDerivWithinAt (fun u => t₀ + l * u) l (Icc 0 σ) u :=
    fun u _ => by simpa using (((hasDerivAt_id u).const_mul l).const_add t₀).hasDerivWithinAt
  have hinj : InjOn (fun u => t₀ + l * u) (Icc 0 σ) := fun a _ b _ h =>
    mul_left_cancel₀ hl.ne' (add_left_cancel h)
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hd hinj G,
    abs_of_pos hl]

namespace LocalSolSetup

variable {d A M Cd Cg t₀ l : ℝ} {f₀ : Vel → Vel → ℝ}

/-- The unscaled iterates are Borel. -/
private theorem localRescaled_iter_borel (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) :
    BorelGas (localRescaledIter t₀ l f₀ n) :=
  measurable_const.mul ((hs.localRescaled_iter_ball n).1.comp (f := fun z : ℝ × Vel × Vel =>
    ((z.1 - t₀) / l, l⁻¹ • z.2.1, z.2.2)) (by fun_prop))

/-- The unscaled iterates are periodic. -/
private theorem localRescaled_iter_periodic (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) :
    Periodic (localRescaledIter t₀ l f₀ n) := by
  intro t x v k
  have hae : ∀ x v, localSolDatum l f₀ (x + l⁻¹ • lat k) v = localSolDatum l f₀ x v := fun x v => by
    simp only [localSolDatum, smul_add, smul_inv_smul₀ hs.hl.ne', hs.data.periodic]
  have hper (n : ℕ) : ∀ t x v, picard (slabMap (localSolDatum l f₀)) n t (x + l⁻¹ • lat k) v =
      picard (slabMap (localSolDatum l f₀)) n t x v := by
    induction n with
    | zero => intro t x v; rfl
    | succ n ih => exact localSol_slabMap_translate hae ih
  simp only [localRescaledIter, smul_add, hper]

/-- The unscaled iterates are dominated by `2 A ε W`. -/
private theorem localRescaled_iter_bound (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) (t : ℝ) (x v : Vel) :
    0 ≤ localRescaledIter t₀ l f₀ n t x v ∧ localRescaledIter t₀ l f₀ n t x v ≤ 2 * A * d * W t x v := by
  have hl := hs.hl
  obtain ⟨h0, h1⟩ := (hs.localRescaled_iter_ball n).2 ((t - t₀) / l) (l⁻¹ • x) v
  refine ⟨mul_nonneg (inv_pos.mpr hl).le h0, ?_⟩
  have h1' := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hl).le
  refine h1'.trans_eq ?_
  have e : t₀ + l * ((t - t₀) / l) = t := by field_simp; ring
  simp only [localSolWeight, e, smul_inv_smul₀ hl.ne']
  field_simp

/-- The unscaled iterates converge to the local solution. -/
private theorem localRescaled_iter_tendsto (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (t : ℝ) (x v : Vel) :
    Tendsto (fun n => localRescaledIter t₀ l f₀ n t x v) atTop (𝓝 (localSolution t₀ l f₀ t x v)) :=
  (hs.localRescaled_iter_spec.1 _ _ _).const_mul l⁻¹

/-- The gain of the rescaled iterates in terms of the unscaled ones. -/
private theorem localRescaled_gain_iter (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) (u : ℝ) (y v : Vel) :
    gain κ (picard (slabMap (localSolDatum l f₀)) n) (picard (slabMap (localSolDatum l f₀)) n) u y v =
      l * l * gain κ (localRescaledIter t₀ l f₀ n) (localRescaledIter t₀ l f₀ n) (t₀ + l * u) (l • y) v := by
  have hl := hs.hl
  have h' : gain κ (localRescaledIter t₀ l f₀ n) (localRescaledIter t₀ l f₀ n) (t₀ + l * u) (l • y) v =
      l⁻¹ * l⁻¹ * gain κ (picard (slabMap (localSolDatum l f₀)) n)
        (picard (slabMap (localSolDatum l f₀)) n) ((t₀ + l * u - t₀) / l) (l⁻¹ • l • y) v :=
    localSol_gain_smul _ _ _
  have e1 : (t₀ + l * u - t₀) / l = u := by field_simp; ring
  rw [h', e1, inv_smul_smul₀ hl.ne']
  field_simp

/-- Dropping the damping in the positive map, in unscaled variables. -/
private theorem localRescaled_energy_pointwise (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc t₀ (t₀ + 2 * l)) (x v : Vel) :
    ENNReal.ofReal (bracket v ^ 2 * localRescaledIter t₀ l f₀ (n + 1) t x v) ≤
      ENNReal.ofReal (bracket v ^ 2 * f₀ (x - (t - t₀) • v) v) +
      ∫⁻ s in Icc t₀ t, ENNReal.ofReal (bracket v ^ 2 *
        gain κ (localRescaledIter t₀ l f₀ n) (localRescaledIter t₀ l f₀ n) s (x - (t - s) • v) v) := by
  have hl := hs.hl
  have hli : 0 ≤ l⁻¹ := (inv_pos.mpr hl).le
  set g := picard (slabMap (localSolDatum l f₀)) n with hg
  set σ := (t - t₀) / l with hσ
  set y := l⁻¹ • x with hy
  have hσm : σ ∈ Icc (0 : ℝ) 2 :=
    ⟨div_nonneg (by linarith [ht.1]) hl.le, (div_le_iff₀ hl).mpr (by linarith [ht.2])⟩
  have hball := hs.localRescaled_iter_ball n
  have hexp : localRescaledIter t₀ l f₀ (n + 1) t x v = l⁻¹ * (attenuation κ g 0 σ y v *
      localSolDatum l f₀ (y - σ • v) v + integratedGain κ g σ y v) := by
    show l⁻¹ * slabMap (localSolDatum l f₀) g σ y v = _
    rw [slabMap_eq _ _ hσm]
  have hdat : l⁻¹ * localSolDatum l f₀ (y - σ • v) v = f₀ (x - (t - t₀) • v) v := by
    simp only [localSolDatum]
    have hx : l • (y - σ • v) = x - (t - t₀) • v := by
      rw [hy, hσ, smul_sub, smul_inv_smul₀ hl.ne', smul_smul, mul_div_cancel₀ _ hl.ne']
    rw [hx]
    field_simp
  have hA1 := hball.attenuation_le_one 0 σ y v
  have ha0 : 0 ≤ localSolDatum l f₀ (y - σ • v) v := (hs.localSolDatum_bound _ _).1
  have hV := sq_nonneg (bracket v)
  have hgn : ∀ u y', 0 ≤ gain κ g g u y' v := fun u y' =>
    gain_nonneg κ v (fun w => (hball.2 _ _ w).1) (fun w => (hball.2 _ _ w).1)
  have hσt : t₀ + l * σ = t := by rw [hσ]; field_simp; ring
  rw [hexp, mul_add, mul_add]
  refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_)
  · rw [← hdat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left ha0 hA1) hli) hV
  · have hcv := localRescaled_lintegral_rescale (t₀ := t₀) (σ := σ) hl (fun s => ENNReal.ofReal
      (bracket v ^ 2 * gain κ (localRescaledIter t₀ l f₀ n) (localRescaledIter t₀ l f₀ n) s (x - (t - s) • v) v))
    rw [hσt] at hcv
    rw [hcv, integratedGain, ← integral_const_mul, ← integral_const_mul]
    refine (conservation_ofReal_integral_le fun u => mul_nonneg hV (mul_nonneg hli
      (mul_nonneg (attenuation_pos _ _ _ _ _ _).le (hgn _ _)))).trans
      (lintegral_mono fun u => ?_)
    have hfl : l • flight σ u y v = x - (t - (t₀ + l * u)) • v := by
      simp only [flight, hy, hσ, smul_sub, smul_inv_smul₀ hl.ne', smul_smul]
      congr 2
      field_simp
      ring
    rw [localRescaled_gain_iter hs n u, hfl, ← ENNReal.ofReal_mul hl.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hG : 0 ≤ gain κ (localRescaledIter t₀ l f₀ n) (localRescaledIter t₀ l f₀ n) (t₀ + l * u)
        (x - (t - (t₀ + l * u)) • v) v :=
      gain_nonneg κ v (fun w => (hs.localRescaled_iter_bound n _ _ w).1)
        (fun w => (hs.localRescaled_iter_bound n _ _ w).1)
    have hA := hball.attenuation_le_one u σ y v
    have hA0 := (attenuation_pos κ g u σ y v).le
    set G := gain κ (localRescaledIter t₀ l f₀ n) (localRescaledIter t₀ l f₀ n) (t₀ + l * u)
        (x - (t - (t₀ + l * u)) • v) v
    have e : bracket v ^ 2 * (l⁻¹ * (attenuation κ g u σ y v * (l * l * G))) =
        l * (bracket v ^ 2 * G) * attenuation κ g u σ y v := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) hA


/-- One step of the energy recursion: `E_{n+1}(t) ≤ E(f₀) + 2 l (2 A ε C_d) sup E_n`. -/
private theorem localRescaled_iter_step (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) {M' : ℝ≥0∞}
    (hM : ∀ s ∈ Icc t₀ (t₀ + 2 * l), conservationEnergy (localRescaledIter t₀ l f₀ n) s ≤ M')
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + 2 * l)) :
    conservationEnergy (localRescaledIter t₀ l f₀ (n + 1)) t ≤
      localRescaledE0 f₀ + ENNReal.ofReal (2 * l * (2 * A * d * Cd)) * M' := by
  have hA := hs.data.localSol_A_pos hs.hd
  have hd := hs.hd
  have hl := hs.hl
  have hCd := hs.hCd
  have hc : 0 ≤ 2 * A * d := by positivity
  have hV : Measurable fun v : Vel => bracket v ^ 2 := conservation_invariant_sq.measurable
  have hb := hs.localRescaled_iter_borel n
  have hper := hs.localRescaled_iter_periodic n
  have hgm := BoltzmannBlowup.gain_measurable κ hb hb
  let F : ℝ × Vel × Vel → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (bracket p.2.2 ^ 2 *
      gain κ (localRescaledIter t₀ l f₀ n) (localRescaledIter t₀ l f₀ n) p.1 p.2.1 p.2.2)
  have hF : Measurable F :=
    ((hV.comp (by fun_prop : Measurable fun p : ℝ × Vel × Vel => p.2.2)).mul hgm).ennreal_ofReal
  have hFp : ∀ u x v (k : Lattice), F (u, x + lat k, v) = F (u, x, v) := fun u x v k => by
    simp only [F, conservation_gain_periodic hper]
  have hD : Measurable fun z : Vel × Vel => ENNReal.ofReal (bracket z.2 ^ 2 * f₀ z.1 z.2) :=
    ((hV.comp measurable_snd).mul hs.data.continuous.measurable).ennreal_ofReal
  have hDp : ∀ x v (k : Lattice), ENNReal.ofReal (bracket (x + lat k, v).2 ^ 2 *
      f₀ (x + lat k, v).1 (x + lat k, v).2) =
      ENNReal.ofReal (bracket (x, v).2 ^ 2 * f₀ (x, v).1 (x, v).2) := fun x v k => by
    simp only [hs.data.periodic]
  have hdm : Measurable fun z : Vel × Vel =>
      ENNReal.ofReal (bracket z.2 ^ 2 * f₀ (z.1 - (t - t₀) • z.2) z.2) :=
    hD.comp (show Measurable fun z : Vel × Vel => (z.1 - (t - t₀) • z.2, z.2) by fun_prop)
  calc conservationEnergy (localRescaledIter t₀ l f₀ (n + 1)) t
      ≤ ∫⁻ z, (ENNReal.ofReal (bracket z.2 ^ 2 * f₀ (z.1 - (t - t₀) • z.2) z.2) +
          ∫⁻ u in Icc t₀ t, F (u, z.1 + (u - t) • z.2, z.2)) ∂phase := by
        refine lintegral_mono fun z => (hs.localRescaled_energy_pointwise n ht z.1 z.2).trans_eq ?_
        congr 1
        refine lintegral_congr fun u => ?_
        simp only [F]
        congr 4
        module
    _ = localRescaledE0 f₀ + ∫⁻ u in Icc t₀ t, ∫⁻ z, F (u, z) ∂phase := by
        rw [lintegral_add_left hdm, conservation_lintegral_phase_line hF hFp]
        congr 1
        have := conservation_lintegral_phase_shear hD hDp (-(t - t₀))
        simpa only [localRescaledE0, neg_smul, ← sub_eq_add_neg] using this
    _ ≤ localRescaledE0 f₀ + ∫⁻ u in Icc t₀ t, ENNReal.ofReal (2 * A * d * Cd) * M' := by
        refine add_le_add le_rfl (setLIntegral_mono' measurableSet_Icc fun u hu => ?_)
        have hu2 : u ∈ Icc t₀ (t₀ + 2 * l) := ⟨hu.1, hu.2.trans ht.2⟩
        have hb' : ∀ y w, 0 ≤ localRescaledIter t₀ l f₀ n u y w ∧
            localRescaledIter t₀ l f₀ n u y w ≤ 2 * A * d * W u y w := fun y w => hs.localRescaled_iter_bound n u y w
        have h2 : 2 ≤ u := hs.ht₀.trans hu.1
        calc ∫⁻ z, F (u, z) ∂phase
            = ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 * (localRescaledIter t₀ l f₀ n u z.1 z.2 *
                loss κ (localRescaledIter t₀ l f₀ n) u z.1 z.2)) ∂phase :=
              localRescaled_phase_balance conservation_invariant_sq hb hc h2 hb'
          _ ≤ ENNReal.ofReal (2 * A * d * Cd) * conservationEnergy (localRescaledIter t₀ l f₀ n) u :=
              localRescaled_phase_loss_le (fun v => sq_nonneg _) hb hc hCd h2 hs.hden hb'
          _ ≤ ENNReal.ofReal (2 * A * d * Cd) * M' := by gcongr; exact hM u hu2
    _ = localRescaledE0 f₀ + ENNReal.ofReal (2 * A * d * Cd) * M' * volume (Icc t₀ t) := by
        rw [setLIntegral_const]
    _ ≤ localRescaledE0 f₀ + ENNReal.ofReal (2 * l * (2 * A * d * Cd)) * M' := by
        refine add_le_add le_rfl ?_
        rw [Real.volume_Icc, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have : 0 ≤ 2 * A * d * Cd := by positivity
        nlinarith [ht.2]

/-- The energies of the unscaled iterates are at most twice the initial energy. -/
private theorem localRescaled_iter_energy (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) :
    ∀ t ∈ Icc t₀ (t₀ + 2 * l), conservationEnergy (localRescaledIter t₀ l f₀ n) t ≤ 2 * localRescaledE0 f₀ := by
  have hA := hs.data.localSol_A_pos hs.hd
  have hd := hs.hd
  have hl := hs.hl
  have hCd := hs.hCd
  have hCg := hs.hCg
  have hsm := hs.small
  induction n with
  | zero =>
    intro t ht
    have : conservationEnergy (localRescaledIter t₀ l f₀ 0) t = 0 := by
      simp [conservationEnergy, localRescaledIter, picard]
    rw [this]; exact bot_le
  | succ n ih =>
    intro t ht
    refine (hs.localRescaled_iter_step n ih ht).trans ?_
    have hc : ENNReal.ofReal (2 * l * (2 * A * d * Cd)) * 2 ≤ 1 := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 ≤ l * A * d * Cg := by positivity
      have h2 : 0 ≤ l * A * d := by positivity
      nlinarith
    calc localRescaledE0 f₀ + ENNReal.ofReal (2 * l * (2 * A * d * Cd)) * (2 * localRescaledE0 f₀)
        = localRescaledE0 f₀ + ENNReal.ofReal (2 * l * (2 * A * d * Cd)) * 2 * localRescaledE0 f₀ := by ring
      _ ≤ localRescaledE0 f₀ + 1 * localRescaledE0 f₀ := by gcongr
      _ = 2 * localRescaledE0 f₀ := by rw [one_mul, two_mul]

/-- Fatou's lemma: the energy of the local solution is at most twice the initial energy. -/
theorem localRescaled_energy (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + 2 * l)) :
    conservationEnergy (localSolution t₀ l f₀) t ≤ 2 * localRescaledE0 f₀ := by
  have hm : ∀ n, Measurable fun z : Vel × Vel =>
      ENNReal.ofReal (bracket z.2 ^ 2 * localRescaledIter t₀ l f₀ n t z.1 z.2) := fun n =>
    ((conservation_invariant_sq.measurable.comp measurable_snd).mul ((hs.localRescaled_iter_borel n).comp
      (show Measurable fun z : Vel × Vel => (t, z.1, z.2) by fun_prop))).ennreal_ofReal
  calc conservationEnergy (localSolution t₀ l f₀) t
      = ∫⁻ z, liminf (fun n => ENNReal.ofReal (bracket z.2 ^ 2 * localRescaledIter t₀ l f₀ n t z.1 z.2))
          atTop ∂phase := by
        refine lintegral_congr fun z => ?_
        exact (((ENNReal.continuous_ofReal.tendsto _).comp
          ((hs.localRescaled_iter_tendsto t z.1 z.2).const_mul _)).liminf_eq).symm
    _ ≤ liminf (fun n => conservationEnergy (localRescaledIter t₀ l f₀ n) t) atTop := lintegral_liminf_le hm
    _ ≤ 2 * localRescaledE0 f₀ := liminf_le_of_frequently_le'
        (Frequently.of_forall fun n => hs.localRescaled_iter_energy n t ht)

/-- The initial energy is finite. -/
private theorem localRescaled_E0_lt_top (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) : localRescaledE0 f₀ < ⊤ := by
  have h1 := hs.data.conserved.1.1
  have h2 := hs.data.conserved.2.2.1
  have hi : Integrable (fun z : Vel × Vel => bracket z.2 ^ 2 * f₀ z.1 z.2) phase :=
    (h1.add h2).congr (ae_of_all _ fun z => by simp only [Pi.add_apply, bracket_sq]; ring)
  exact hi.lintegral_lt_top

/-- The local solution satisfies the hypotheses of the conservation argument after time
two. -/
theorem localRescaled_late (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) :
    LocalRescaledLate (localSolution t₀ l f₀) t₀ (t₀ + 2 * l) (2 * A * d) :=
  ⟨hs.borel, hs.periodic, hs.ht₀, by linarith [hs.hl],
    by have := hs.data.localSol_A_pos hs.hd; have := hs.hd; positivity,
    fun t ht x v => ⟨(hs.bounds ht x v).1, (hs.bounds ht x v).2.1⟩, hs.lines,
    ⟨2 * localRescaledE0 f₀, ENNReal.mul_lt_top (by simp) hs.localRescaled_E0_lt_top,
      fun t ht => hs.localRescaled_energy ht⟩⟩

/-- The local solution starts with the conserved quantities of the datum. -/
theorem localRescaled_conserved_init (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) :
    Conserved d (localSolution t₀ l f₀) t₀ := by
  have h := hs.data.conserved
  unfold Conserved ConservesMoment at h ⊢
  simp only [hs.init]
  exact h

end LocalSolSetup

end BoltzmannBlowup.Torus
