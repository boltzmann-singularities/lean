module

public import BoltzmannBlowup.Torus.Regularity.Collision
public import BoltzmannBlowup.Torus.Regularity.VolterraStep
public import BoltzmannBlowup.Torus.Regularity.VolterraInput

/-!
# The Volterra inequalities of §3.3

The induction of §3.3 (`sec:reg`) on the order `k ≤ 8` with the per-order norms `N_k`
(`volterraNorm`, `Torus/Regularity/JetNorm.lean`):

* every iterate is phase regular with locally bounded jets
  (`iter_qual`, using `collision_regular` and `volterra_signedSlabMap_regular`);
* one step of the iteration costs the time integral of the collision term
  in the moving frame (`volterra_step`) plus the datum (`volterra_free_jet`);
* at order zero the mixed estimate `volterra_collision_zero`, and at order
  `k+1` the bilinear estimate `volterra_collision_bilinear` with the lower orders
  bounded by induction, give `M_{k,n+1}(t) ≤ a + b ∫₀ᵗ M_{k,n}`, hence a bound
  `a e^{bS}` uniform in `n` (`volterra_gronwall`);
* by bilinearity the differences satisfy `d_{8,n+1}(t) ≤ B ∫₀ᵗ d_{8,n}`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- Locally bounded jets before the focus. -/
private def LocBdd (g : Gas) : Prop :=
  ∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M

private theorem phaseRegular_zero : PhaseRegular (0 : Gas) :=
  (FamilyRegular.const (N := 8) (f := fun _ : Vel × Vel => (0 : ℝ)) contDiff_const).congr
    fun _ _ => rfl

private theorem locBdd_zero : LocBdd 0 := fun _ _ =>
  ⟨0, fun t _ => by rw [← volterra_norm_eight, volterra_norm_zero]; exact bot_le⟩

private theorem collisionGas_zero : collisionGas 0 = 0 := by
  funext s y v; exact collisionRhs_zero s y v

private theorem collisionGas_sub_zero (f : Gas) : collisionGas f - collisionGas 0 = collisionGas f := by
  rw [collisionGas_zero, sub_zero]

private theorem signedIter_succ (d : ℝ) (n : ℕ) :
    signedIter d (n + 1) = signedSlabMap d (signedIter d n) := rfl

/-- The Gronwall bound for the Volterra inequality with a source term. -/
private theorem volterra_gronwall {φ : ℕ → ℝ → ℝ≥0∞} {S a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : ∀ t ∈ Icc 0 S, φ 0 t ≤ ENNReal.ofReal a)
    (hs : ∀ n, ∀ t ∈ Icc 0 S,
      φ (n + 1) t ≤ ENNReal.ofReal a + ENNReal.ofReal b * ∫⁻ u in Icc 0 t, φ n u) :
    ∀ n, ∀ t ∈ Icc 0 S, φ n t ≤ ENNReal.ofReal (a * Real.exp (b * t)) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    refine (h0 t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have := Real.one_le_exp (mul_nonneg hb ht.1)
    nlinarith
  | succ n ih =>
    intro t ht
    refine (hs n t ht).trans ?_
    have hmono : ∫⁻ u in Icc 0 t, φ n u ≤
        ∫⁻ u in Icc 0 t, ENNReal.ofReal (a * Real.exp (b * u)) :=
      setLIntegral_mono' measurableSet_Icc fun u hu => ih u ⟨hu.1, hu.2.trans ht.2⟩
    have hc : Continuous (fun u : ℝ => b * (a * Real.exp (b * u))) := by fun_prop
    have hint : ENNReal.ofReal b * ∫⁻ u in Icc 0 t, ENNReal.ofReal (a * Real.exp (b * u)) =
        ENNReal.ofReal (a * Real.exp (b * t) - a) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp_rw [← ENNReal.ofReal_mul hb]
      rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc fun u _ => by positivity)]
      congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => a * Real.exp (b * u)) (fun u _ => by
          have := (((hasDerivAt_id' u).const_mul b).exp).const_mul a
          convert this using 1
          ring) (hc.intervalIntegrable _ _)]
      simp
    have hsub : 0 ≤ a * Real.exp (b * t) - a := by
      have := Real.one_le_exp (mul_nonneg hb ht.1)
      nlinarith
    calc ENNReal.ofReal a + ENNReal.ofReal b * ∫⁻ u in Icc 0 t, φ n u
        ≤ ENNReal.ofReal a + ENNReal.ofReal (a * Real.exp (b * t) - a) := by
          rw [← hint]; gcongr
      _ = ENNReal.ofReal (a * Real.exp (b * t)) := by
          rw [← ENNReal.ofReal_add ha hsub]; congr 1; ring

/-- Every signed iterate is phase regular with locally bounded jets. -/
private theorem iter_bound_step {d : ℝ} {n : ℕ} (hreg : PhaseRegular (signedIter d n))
    (hloc : LocBdd (signedIter d n)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    volterraNorm k (signedIter d (n + 1)) t ≤
      (∫⁻ s in Icc 0 t, volterraNorm k (collisionGas (signedIter d n)) s) +
        volterraNorm k (signedSlabMap d 0) t := by
  have hQ := collision_regular hreg hloc
  have hQ0 : PhaseRegular (collisionGas 0) := by rw [collisionGas_zero]; exact phaseRegular_zero
  have hc1 := volterra_movingFrame_contDiff (volterra_signedSlabMap_regular (d := d) hQ) ht
  have hc0 := volterra_movingFrame_contDiff (volterra_signedSlabMap_regular (d := d) hQ0) ht
  have h := volterra_norm_add_le (k := k) (h := signedIter d (n + 1))
    (h₁ := signedSlabMap d (signedIter d n) - signedSlabMap d 0) (h₂ := signedSlabMap d 0)
    (t := t) (fun w => by simp [movingFrame, signedIter_succ]) (hc1.sub hc0) hc0
  have := volterra_step (d := d) hQ hQ0 ht k
  rw [collisionGas_sub_zero] at this
  exact h.trans (add_le_add this le_rfl)

/-- Every signed iterate is phase regular with locally bounded jets. -/
private theorem iter_qual {d : ℝ} (hd : 0 < d) (n : ℕ) :
    PhaseRegular (signedIter d n) ∧ LocBdd (signedIter d n) := by
  induction n with
  | zero => exact ⟨phaseRegular_zero, locBdd_zero⟩
  | succ n ih =>
    have hQ := collision_regular ih.1 ih.2
    refine ⟨volterra_signedSlabMap_regular hQ, fun S hS => ?_⟩
    obtain ⟨C, hC, hbil⟩ := volterra_collision_bilinear S hS
    obtain ⟨M, hM⟩ := ih.2 S hS
    obtain ⟨Cf, hCf, hfree⟩ := volterra_free_jet
    refine ⟨Cf * d + C * 81 * (max M 0 * max M 0) * max S 0, fun t ht => ?_⟩
    have htI : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    rw [← volterra_norm_eight]
    refine (iter_bound_step ih.1 ih.2 htI 8).trans ?_
    have hM' : ∀ s ∈ Icc 0 t, ∀ i, volterraNorm i (signedIter d n) s ≤ ENNReal.ofReal (max M 0) :=
      fun s hs i => (volterra_norm_le_jetNorm i _ s).trans ((hM s ⟨hs.1, hs.2.trans ht.2⟩).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    have hQb : ∀ s ∈ Icc 0 t, volterraNorm 8 (collisionGas (signedIter d n)) s ≤
        ENNReal.ofReal (C * 81 * (max M 0 * max M 0)) := by
      intro s hs
      have h := hbil _ _ ih.1 phaseRegular_zero ih.2 locBdd_zero s
        ⟨hs.1, hs.2.trans ht.2⟩ 8 le_rfl
      rw [collisionGas_sub_zero] at h
      refine h.trans ?_
      have hb := volterra_bil_le (k := 8) (X := fun i => volterraNorm i (signedIter d n - 0) s)
        (Y := fun j => volterraNorm j (signedIter d n) s + volterraNorm j 0 s)
        (b := ENNReal.ofReal (max M 0) * ENNReal.ofReal (max M 0)) (fun i j _ => by
          simp only [sub_zero, volterra_norm_zero, add_zero]
          exact mul_le_mul' (hM' s hs i) (hM' s hs j))
      refine (mul_le_mul' le_rfl hb).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      norm_num
      ring
    calc (∫⁻ s in Icc 0 t, volterraNorm 8 (collisionGas (signedIter d n)) s) +
          volterraNorm 8 (signedSlabMap d 0) t
        ≤ (∫⁻ _ in Icc 0 t, ENNReal.ofReal (C * 81 * (max M 0 * max M 0))) +
            ENNReal.ofReal (Cf * d) :=
          add_le_add (setLIntegral_mono' measurableSet_Icc hQb)
            ((volterra_norm_le_jetNorm 8 _ t).trans (hfree d hd.le t htI))
      _ = ENNReal.ofReal (C * 81 * (max M 0 * max M 0) * t) + ENNReal.ofReal (Cf * d) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Cf * d + C * 81 * (max M 0 * max M 0) * max S 0) := by
          rw [← ENNReal.ofReal_add (by have := ht.1; positivity) (by positivity), add_comm]
          refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
          exact mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left _ _)) (by positivity)

/-- The order induction of §3.3: uniform bounds for the iterates at every
order `k ≤ 8` on `[0,S]`. -/
private theorem iter_uniform {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) {S : ℝ} (hS : S < 1) :
    ∀ k ≤ 8, ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ t ∈ Icc 0 S,
      volterraNorm k (signedIter d n) t ≤ ENNReal.ofReal M := by
  obtain ⟨Cf, hCf, hfree⟩ := volterra_free_jet
  have hfree' : ∀ k, ∀ t ∈ Icc 0 S, volterraNorm k (signedSlabMap d 0) t ≤
      ENNReal.ofReal (Cf * d) := fun k t ht =>
    (volterra_norm_le_jetNorm k _ t).trans (hfree d hd.le t ⟨ht.1, by linarith [ht.2]⟩)
  have hinit : ∀ k x, ∀ t ∈ Icc 0 S, volterraNorm k (signedIter d 0) t ≤ ENNReal.ofReal x :=
    fun k _ t _ => by
      rw [show signedIter d 0 = 0 from rfl, volterra_norm_zero]; exact bot_le
  have hst (k : ℕ) (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) :=
    iter_bound_step (iter_qual hd n).1 (iter_qual hd n).2
      (t := t) ⟨ht.1, by linarith [ht.2]⟩ k
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨C0, hC0, hz⟩ := volterra_collision_zero S hS
    set a := Cf * d
    set b := C0 * (2 * d)
    have hb : 0 ≤ b := by positivity
    have hg := volterra_gronwall (φ := fun n t => volterraNorm 0 (signedIter d n) t) (S := S)
      (a := a) (b := b) (by positivity) hb (hinit 0 _) (fun n t ht => by
        refine (hst 0 n t ht).trans ?_
        rw [add_comm]
        gcongr
        · exact hfree' 0 t ht
        · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_mono' measurableSet_Icc fun s hs =>
            hz (2 * d) (by positivity) _ (signedIter_ball hd hds n) s
              ⟨hs.1, hs.2.trans ht.2⟩)
    refine ⟨a * Real.exp (b * S), by positivity, fun n t ht => (hg n t ht).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
    gcongr
    exact ht.2
  | succ k ih =>
    intro hk
    obtain ⟨M', hM'0, hM'⟩ := ih (by omega)
    obtain ⟨C, hC, hbil⟩ := volterra_collision_bilinear S hS
    set K : ℝ := (((k + 1 + 1) * (k + 1 + 1) : ℕ) : ℝ)
    have hK : 0 ≤ K := by positivity
    set a := Cf * d + C * K * (M' * M') * max S 0
    set b := C * K * (2 * M')
    have hb : 0 ≤ b := by positivity
    have hlow : ∀ n, ∀ s ∈ Icc 0 S, ∀ i ≤ k,
        volterraNorm i (signedIter d n) s ≤ ENNReal.ofReal M' :=
      fun n s hs i hi => (volterra_norm_mono hi _ s).trans (hM' n s hs)
    have hQ : ∀ n, ∀ s ∈ Icc 0 S, volterraNorm (k + 1) (collisionGas (signedIter d n)) s ≤
        ENNReal.ofReal (C * K * (M' * M')) +
          ENNReal.ofReal b * volterraNorm (k + 1) (signedIter d n) s := by
      intro n s hs
      have h := hbil _ _ (iter_qual hd n).1 phaseRegular_zero (iter_qual hd n).2 locBdd_zero s
        hs (k + 1) hk
      rw [collisionGas_sub_zero] at h
      refine h.trans ?_
      set φ := volterraNorm (k + 1) (signedIter d n) s
      have hbl := volterra_bil_le (k := k + 1) (X := fun i => volterraNorm i (signedIter d n - 0) s)
        (Y := fun j => volterraNorm j (signedIter d n) s + volterraNorm j 0 s)
        (b := ENNReal.ofReal M' * φ + ENNReal.ofReal M' * φ +
          ENNReal.ofReal M' * ENNReal.ofReal M') (fun i j hij => by
          simp only [sub_zero, volterra_norm_zero, add_zero]
          by_cases hi : i = k + 1
          · have hj : j = 0 := by omega
            subst hi hj
            calc volterraNorm (k + 1) (signedIter d n) s * volterraNorm 0 (signedIter d n) s
                ≤ φ * ENNReal.ofReal M' := mul_le_mul' le_rfl (hlow n s hs 0 (by omega))
              _ ≤ _ := by rw [mul_comm]; exact le_self_add.trans le_self_add
          by_cases hj : j = k + 1
          · have hi0 : i = 0 := by omega
            subst hi0 hj
            calc volterraNorm 0 (signedIter d n) s * volterraNorm (k + 1) (signedIter d n) s
                ≤ ENNReal.ofReal M' * φ := mul_le_mul' (hlow n s hs 0 (by omega)) le_rfl
              _ ≤ _ := le_add_self.trans le_self_add
          · exact (mul_le_mul' (hlow n s hs i (by omega)) (hlow n s hs j (by omega))).trans
              le_add_self)
      refine (mul_le_mul' le_rfl hbl).trans (le_of_eq ?_)
      have hKe : (((k + 1 + 1) * (k + 1 + 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal K := by
        rw [ENNReal.ofReal_natCast]
      rw [hKe, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      rw [show ENNReal.ofReal 2 = 2 by norm_num]
      ring
    have hg := volterra_gronwall (φ := fun n t => volterraNorm (k + 1) (signedIter d n) t) (S := S)
      (a := a) (b := b) (by positivity) hb (hinit (k + 1) _) (fun n t ht => by
        refine (hst (k + 1) n t ht).trans ?_
        have hI : ∫⁻ s in Icc 0 t, volterraNorm (k + 1) (collisionGas (signedIter d n)) s ≤
            ENNReal.ofReal (C * K * (M' * M') * max S 0) +
              ENNReal.ofReal b * ∫⁻ s in Icc 0 t, volterraNorm (k + 1) (signedIter d n) s := by
          refine (setLIntegral_mono' measurableSet_Icc fun s hs =>
            hQ n s ⟨hs.1, hs.2.trans ht.2⟩).trans ?_
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact ht.2.trans (le_max_left _ _)
        calc (∫⁻ s in Icc 0 t, volterraNorm (k + 1) (collisionGas (signedIter d n)) s) +
              volterraNorm (k + 1) (signedSlabMap d 0) t
            ≤ (ENNReal.ofReal (C * K * (M' * M') * max S 0) +
                ENNReal.ofReal b * ∫⁻ s in Icc 0 t, volterraNorm (k + 1) (signedIter d n) s) +
                ENNReal.ofReal (Cf * d) := add_le_add hI (hfree' _ t ht)
          _ = ENNReal.ofReal a +
                ENNReal.ofReal b * ∫⁻ s in Icc 0 t, volterraNorm (k + 1) (signedIter d n) s := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity)]
            ring)
    refine ⟨a * Real.exp (b * S), by positivity, fun n t ht => (hg n t ht).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
    gcongr
    exact ht.2

/-- The two Volterra inequalities of §3.3 in the weighted jet norm `N_8`
(`jetNorm`) on `[0,S]`, `S < 1`: the iterates are bounded uniformly in `n`,
and the differences satisfy `d_{8,n+1}(t) ≤ B ∫₀ᵗ d_{8,n}`.
The first iterate is the free transport of the datum (`volterra_free_jet`). In
the moving frame the iteration is a time integral at a fixed phase point
and `W_*` is transported (`volterra_step`). By the estimates of §3.1–§3.2
(`volterra_collision_zero`, `volterra_collision_bilinear`) with the lower orders
bounded by induction, `M_{k,n+1} ≤ a + b ∫ M_{k,n}` (`iter_uniform`); then
bilinearity, `Q(g^{n+1},g^{n+1}) - Q(gⁿ,gⁿ) = Q(g^{n+1}-gⁿ, g^{n+1}) +
Q(gⁿ, g^{n+1}-gⁿ)`, gives the inequality for the differences. -/
theorem signedIter_jet_volterra {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) :
    ∀ S < 1, ∃ B M : ℝ, 0 ≤ B ∧ 0 ≤ M ∧ ∀ t ∈ Icc 0 S,
      (∀ n, jetNorm (signedIter d n) t ≤ ENNReal.ofReal M) ∧
      ∀ n, jetNorm (iterDiff d (n + 1)) t ≤
        ENNReal.ofReal B * ∫⁻ u in Icc 0 t, jetNorm (iterDiff d n) u := by
  intro S hS
  obtain ⟨M, hM0, hM⟩ := iter_uniform hd hds hS 8 le_rfl
  obtain ⟨C, hC, hbil⟩ := volterra_collision_bilinear S hS
  refine ⟨C * 81 * (2 * M), M, by positivity, hM0, fun t ht => ⟨fun n => ?_, fun n => ?_⟩⟩
  · rw [← volterra_norm_eight]; exact hM n t ht
  have htI : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have hq1 := iter_qual hd (n + 1)
  have hq0 := iter_qual hd n
  have he : iterDiff d (n + 1) =
      signedSlabMap d (signedIter d (n + 1)) - signedSlabMap d (signedIter d n) := rfl
  have hed : signedIter d (n + 1) - signedIter d n = iterDiff d n := rfl
  rw [← volterra_norm_eight, he]
  refine (volterra_step (collision_regular hq1.1 hq1.2) (collision_regular hq0.1 hq0.2) htI 8).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
  have hsS : s ∈ Icc 0 S := ⟨hs.1, hs.2.trans ht.2⟩
  refine (hbil _ _ hq1.1 hq0.1 hq1.2 hq0.2 s hsS 8 le_rfl).trans ?_
  rw [hed]
  have hbl := volterra_bil_le (k := 8) (X := fun i => volterraNorm i (iterDiff d n) s)
    (Y := fun j => volterraNorm j (signedIter d (n + 1)) s + volterraNorm j (signedIter d n) s)
    (b := jetNorm (iterDiff d n) s * ENNReal.ofReal (2 * M)) (fun i j _ => by
      refine mul_le_mul' (volterra_norm_le_jetNorm i _ s) ?_
      rw [show 2 * M = M + M by ring, ENNReal.ofReal_add hM0 hM0]
      exact add_le_add ((volterra_norm_mono (by omega) _ s).trans (hM _ s hsS))
        ((volterra_norm_mono (by omega) _ s).trans (hM _ s hsS)))
  refine (mul_le_mul' le_rfl hbl).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ C * 81), ENNReal.ofReal_mul hC,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [ENNReal.ofReal_ofNat]
  push_cast
  ring

end BoltzmannBlowup.Torus
