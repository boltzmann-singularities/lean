module

public import BoltzmannBlowup.Torus.Global.RescaledTail
public import BoltzmannBlowup.Torus.Global.RescaledBase

/-!
# Continuity of the rescaled slab map after time two

For the local extension of §5.1 (`sec:global`). The rescaled weight
`localSolWeight t₀ l` of the local problem is evaluated after time two. There
the density and the gain of `W` are bounded uniformly (`localSol_density_late`,
`localSol_gain_late`) and have uniformly small velocity tails
(`localRescaled_density_tail`, `localRescaled_gain_tail`). The proofs of
`Conservation.SlabMapContinuity` therefore show, without the exceptional time
`t = 1`, that the slab map of the rescaled problem preserves continuity on
`[0,2] × ℝ⁶` (`localRescaled_slabMap_continuousOn`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The rescaled weight at nonnegative times is evaluated after time two. -/
private theorem localRescaled_time_ge {t₀ l : ℝ} (ht₀ : 2 ≤ t₀) (hl : 0 < l) {s : ℝ} (hs : 0 ≤ s) :
    2 ≤ t₀ + l * s := by nlinarith

private theorem localCont_norm_le_bracket (v : Vel) : ‖v‖ ≤ bracket v :=
  Real.le_sqrt_of_sq_le (by linarith)

private theorem localCont_one_le_bracket (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- A sequence of reals with `n^{-e} → 0`. -/
private theorem localCont_exists_nat_rpow_le {e A ε c : ℝ} (he : 0 < e) (hε : 0 < ε) (hc : 0 < c)
    (B : ℝ) : ∃ n : ℕ, B < n ∧ A * (((n : ℝ) - B) / c) ^ (-e) ≤ ε := by
  have h1 : Tendsto (fun n : ℕ => A * (((n : ℝ) - B) / c) ^ (-e)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop he).comp
      ((tendsto_atTop_add_const_right _ (-B) tendsto_natCast_atTop_atTop).atTop_div_const
        hc)).const_mul A
    simpa [sub_eq_add_neg] using this
  obtain ⟨n, hn1, hn2⟩ := ((h1.eventually (ge_mem_nhds hε)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B))).exists
  exact ⟨n, hn2, hn1⟩

section Ball

variable {t₀ l R : ℝ} {h : Gas}

private theorem localCont_radius_nonneg (hh : WBall (localSolWeight t₀ l) R h) : 0 ≤ R := by
  have h0 := (hh.2 0 0 0).1.trans (hh.2 0 0 0).2
  exact nonneg_of_mul_nonneg_left h0 (W_pos _ _ _)

private theorem localCont_abs_le_const (hh : WBall (localSolWeight t₀ l) R h) {Cw : ℝ}
    (hW : ∀ t x v, W t x v ≤ Cw) (t : ℝ) (x v : Vel) : |h t x v| ≤ R * Cw := by
  rw [abs_of_nonneg (hh.2 t x v).1]
  exact (hh.2 t x v).2.trans (mul_le_mul_of_nonneg_left (hW _ _ _) (localCont_radius_nonneg hh))

private theorem localCont_slice_meas (hh : WBall (localSolWeight t₀ l) R h) (s : ℝ) (y : Vel) :
    Measurable (h s y) :=
  hh.1.comp (show Measurable (fun w : Vel => (s, y, w)) by fun_prop)

private theorem localCont_slice_integrable (ht₀ : 2 ≤ t₀) (hl : 0 < l)
    (hh : WBall (localSolWeight t₀ l) R h) {s : ℝ} (hs : 0 ≤ s) (y : Vel) : Integrable (h s y) := by
  obtain ⟨Cd, -, hd⟩ := localSol_density_late
  have hWi : Integrable (fun w => W (t₀ + l * s) (l • y) w) := by
    refine ⟨(W_slice_measurable _ _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => (W_pos _ _ w).le)]
    exact (hd _ (localRescaled_time_ge ht₀ hl hs) _).trans_lt ENNReal.ofReal_lt_top
  exact (hWi.const_mul R).mono' (localCont_slice_meas hh s y).aestronglyMeasurable
    (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh.2 s y w).1]; exact (hh.2 s y w).2)

private theorem localCont_gainTerm_slice_meas (hh : WBall (localSolWeight t₀ l) R h) (s : ℝ) (y v : Vel) :
    Measurable (gainTerm κ (h s y) (h s y) v) := by
  have e : gainTerm κ (h s y) (h s y) v =
      fun p => h s y (postV v p.1 p.2.val) * h s y (postW v p.1 p.2.val) :=
    funext fun p => gainTerm_kappa _ _ _ _
  rw [e]
  have h1 : Measurable (fun p : CollisionSpace => postV v p.1 p.2.val) := by
    unfold postV; fun_prop
  have h2 : Measurable (fun p : CollisionSpace => postW v p.1 p.2.val) := by
    unfold postW; fun_prop
  exact ((localCont_slice_meas hh s y).comp h1).mul ((localCont_slice_meas hh s y).comp h2)

private theorem localCont_gain_integrable (ht₀ : 2 ≤ t₀) (hl : 0 < l)
    (hh : WBall (localSolWeight t₀ l) R h) {s : ℝ} (hs : 0 ≤ s) (y v : Vel) :
    Integrable (gainTerm κ (h s y) (h s y) v) collisionMeasure := by
  obtain ⟨Cg, -, hg⟩ := localSol_gain_late
  have hR := localCont_radius_nonneg hh
  refine ⟨(localCont_gainTerm_slice_meas hh s y v).aestronglyMeasurable, ?_⟩
  change ∫⁻ p, ‖gainTerm κ (h s y) (h s y) v p‖ₑ ∂collisionMeasure < ⊤
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := R * R))
    ((hg _ (localRescaled_time_ge ht₀ hl hs) (l • y) v).trans_lt ENNReal.ofReal_lt_top))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (mul_nonneg hR hR), gainTerm_kappa]
  have h₁ := hh.2 s y (postV v p.1 p.2.val)
  have h₂ := hh.2 s y (postW v p.1 p.2.val)
  rw [abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul h₁.2 h₂.2 h₂.1
    ((mul_nonneg hR (W_pos _ _ _).le))).trans_eq (by simp only [localSolWeight]; ring))

variable {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]
  {T : ι → ℝ} {X V : ι → Vel} {t : ℝ} {x v : Vel}

omit [F.IsCountablyGenerated] in
private theorem localCont_tendsto_slice (hc : ContinuousOn (fun p : ℝ × Vel × Vel =>
      h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (ht : t ∈ Icc (0 : ℝ) 2) (hT : Tendsto T F (𝓝 t)) (hI : ∀ᶠ i in F, T i ∈ Icc (0 : ℝ) 2)
    (hX : Tendsto X F (𝓝 x)) {W' : ι → Vel} {w : Vel} (hW : Tendsto W' F (𝓝 w)) :
    Tendsto (fun i => h (T i) (X i) (W' i)) F (𝓝 (h t x w)) :=
  (hc (t, x, w) ⟨ht, mem_univ _⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hT.prodMk_nhds (hX.prodMk_nhds hW),
      hI.mono fun _ hi => ⟨hi, mem_univ _⟩⟩)

/-- Continuity of the density of a continuous density of the rescaled weighted ball. -/
private theorem localRescaled_density_tendsto (ht₀ : 2 ≤ t₀) (hl : 0 < l) (hh : WBall (localSolWeight t₀ l) R h)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (ht : t ∈ Icc (0 : ℝ) 2) (hT : Tendsto T F (𝓝 t))
    (hI : ∀ᶠ i in F, T i ∈ Icc (0 : ℝ) 2) (hX : Tendsto X F (𝓝 x)) :
    Tendsto (fun i => ∫ w, h (T i) (X i) w) F (𝓝 (∫ w, h t x w)) := by
  obtain ⟨Cw, -, hW⟩ := W_bounded
  obtain ⟨Cd, hCd, hd⟩ := localRescaled_density_tail
  have hR := localCont_radius_nonneg hh
  have htail1 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) (y : Vel) {n : ℕ} (hn : 0 < (n : ℝ)) :
      ∫⁻ a in (Metric.closedBall (0 : Vel) n)ᶜ, ‖h s y a‖ₑ ≤
        ENNReal.ofReal (R * Cd * (((n : ℝ) - 0) / 1) ^ (-δ)) := by
    calc ∫⁻ a in (Metric.closedBall (0 : Vel) n)ᶜ, ‖h s y a‖ₑ
        ≤ ∫⁻ a in (Metric.closedBall (0 : Vel) n)ᶜ,
            ENNReal.ofReal R * fastPart (t₀ + l * s) (l • y) n a := by
          refine setLIntegral_mono' measurableSet_closedBall.compl fun a ha => ?_
          have hna : (n : ℝ) ≤ bracket a := by
            have : (n : ℝ) < ‖a‖ := by simpa using ha
            exact this.le.trans (localCont_norm_le_bracket a)
          unfold fastPart
          rw [indicator_of_mem (show a ∈ {u : Vel | (n : ℝ) ≤ bracket u} from hna),
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh.2 s y a).1, ← ENNReal.ofReal_mul hR]
          exact ENNReal.ofReal_le_ofReal (hh.2 s y a).2
      _ ≤ ∫⁻ a, ENNReal.ofReal R * fastPart (t₀ + l * s) (l • y) n a :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal R * ∫⁻ a, fastPart (t₀ + l * s) (l • y) n a :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal R * ENNReal.ofReal (Cd * (n : ℝ) ^ (-δ)) := by
          gcongr; exact hd _ (localRescaled_time_ge ht₀ hl hs.1) _ n hn
      _ = _ := by
          rw [← ENNReal.ofReal_mul hR, sub_zero, div_one]; congr 1; ring
  refine tendsto_integral_of_tail (fun n : ℕ => Metric.closedBall (0 : Vel) n)
    (fun _ => measurableSet_closedBall) (fun _ => measure_closedBall_lt_top)
    (hb := fun i a => localCont_abs_le_const hh hW (T i) (X i) a)
    (fun a => localCont_tendsto_slice hc ht hT hI hX tendsto_const_nhds) ?_
    (localCont_slice_integrable ht₀ hl hh ht.1 x) ?_
  · filter_upwards [hI] with i hi using localCont_slice_integrable ht₀ hl hh hi.1 (X i)
  · intro ε hε
    obtain ⟨n, hn, hnε⟩ := localCont_exists_nat_rpow_le (A := R * Cd) (by norm_num [δ] :
      (0 : ℝ) < δ) hε one_pos 0
    refine ⟨n, ?_, (htail1 ht x hn).trans (ENNReal.ofReal_le_ofReal hnε)⟩
    filter_upwards [hI] with i hi
    exact (htail1 hi (X i) hn).trans (ENNReal.ofReal_le_ofReal hnε)

/-- Continuity of the gain of a continuous density of the rescaled weighted ball. -/
private theorem localRescaled_gain_tendsto (ht₀ : 2 ≤ t₀) (hl : 0 < l) (hh : WBall (localSolWeight t₀ l) R h)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (ht : t ∈ Icc (0 : ℝ) 2) (hT : Tendsto T F (𝓝 t))
    (hI : ∀ᶠ i in F, T i ∈ Icc (0 : ℝ) 2) (hX : Tendsto X F (𝓝 x)) (hV : Tendsto V F (𝓝 v)) :
    Tendsto (fun i => gain κ h h (T i) (X i) (V i)) F (𝓝 (gain κ h h t x v)) := by
  obtain ⟨Cw, -, hW⟩ := W_bounded
  obtain ⟨Cg, hCg, hg⟩ := localRescaled_gain_tail
  have hR := localCont_radius_nonneg hh
  set A := ‖v‖ + 1 with hA
  have hVA : ∀ᶠ i in F, ‖V i‖ ≤ A :=
    (hV.norm.eventually (gt_mem_nhds (show ‖v‖ < A by rw [hA]; linarith))).mono fun _ h => h.le
  let S : ℕ → Set CollisionSpace := fun n => Prod.fst ⁻¹' Metric.closedBall (0 : Vel) n
  have hSm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_closedBall.preimage measurable_fst
  have hSf : ∀ n, collisionMeasure (S n) < ∞ := by
    intro n
    have : S n = Metric.closedBall (0 : Vel) n ×ˢ univ := by ext p; simp [S]
    rw [this, collisionMeasure, Measure.prod_prod, smul_apply, smul_eq_mul]
    refine ENNReal.mul_lt_top measure_closedBall_lt_top (ENNReal.mul_lt_top ?_ (measure_lt_top _ _))
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))
  have htail1 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) (y w : Vel)
      (hw : ‖w‖ ≤ A) {n : ℕ} (hn : A < n) :
      ∫⁻ p in (S n)ᶜ, ‖gainTerm κ (h s y) (h s y) w p‖ₑ ∂collisionMeasure ≤
        ENNReal.ofReal (R * R * Cg * (((n : ℝ) - A) / 2) ^ (-(1 + δ))) := by
    set r := ((n : ℝ) - A) / 2 with hr
    have hr0 : 0 < r := by rw [hr]; linarith
    calc ∫⁻ p in (S n)ᶜ, ‖gainTerm κ (h s y) (h s y) w p‖ₑ ∂collisionMeasure
        ≤ ∫⁻ p in (S n)ᶜ, ENNReal.ofReal (R * R) * tailProd (t₀ + l * s) (l • y) r
            (postV w p.1 p.2.val) (postW w p.1 p.2.val) ∂collisionMeasure := by
          refine setLIntegral_mono' (hSm n).compl fun p hp => ?_
          have hnp : (n : ℝ) < ‖p.1‖ := by simpa [S] using hp
          have hmax : r ≤ max (bracket (postV w p.1 p.2.val)) (bracket (postW w p.1 p.2.val)) := by
            have hm := collision_momentum w p.1 p.2.val
            have h1' : ‖p.1‖ ≤ ‖postV w p.1 p.2.val‖ + ‖postW w p.1 p.2.val‖ + ‖w‖ := by
              have : p.1 = postV w p.1 p.2.val + postW w p.1 p.2.val - w := by
                rw [hm]; abel
              calc ‖p.1‖ = ‖postV w p.1 p.2.val + postW w p.1 p.2.val - w‖ := by rw [← this]
                _ ≤ ‖postV w p.1 p.2.val + postW w p.1 p.2.val‖ + ‖w‖ := norm_sub_le _ _
                _ ≤ _ := by gcongr; exact norm_add_le _ _
            have h2' := localCont_norm_le_bracket (postV w p.1 p.2.val)
            have h3' := localCont_norm_le_bracket (postW w p.1 p.2.val)
            have h4' := le_max_left (bracket (postV w p.1 p.2.val)) (bracket (postW w p.1 p.2.val))
            have h5' := le_max_right (bracket (postV w p.1 p.2.val)) (bracket (postW w p.1 p.2.val))
            rw [hr]
            linarith
          unfold tailProd
          rw [ite_eq_left hmax, gainTerm_kappa, Real.eNorm_eq_ofReal_abs]
          have h₁ := hh.2 s y (postV w p.1 p.2.val)
          have h₂ := hh.2 s y (postW w p.1 p.2.val)
          rw [abs_of_nonneg (mul_nonneg h₁.1 h₂.1), ← ENNReal.ofReal_mul (W_pos _ _ _).le,
            ← ENNReal.ofReal_mul (mul_nonneg hR hR)]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul h₁.2 h₂.2 h₂.1
            ((mul_nonneg hR (W_pos _ _ _).le))).trans_eq (by simp only [localSolWeight]; ring))
      _ ≤ ∫⁻ p, ENNReal.ofReal (R * R) * tailProd (t₀ + l * s) (l • y) r
            (postV w p.1 p.2.val) (postW w p.1 p.2.val) ∂collisionMeasure :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (R * R) * ∫⁻ p, tailProd (t₀ + l * s) (l • y) r
            (postV w p.1 p.2.val) (postW w p.1 p.2.val) ∂collisionMeasure :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (R * R) * ENNReal.ofReal (Cg * 1 ^ 2 * r ^ (-(1 + δ))) := by
          gcongr; exact hg _ (localRescaled_time_ge ht₀ hl hs.1) _ w r hr0
      _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hR hR)]; congr 1; ring
  have hpost (p : CollisionSpace) : Tendsto (fun i => postV (V i) p.1 p.2.val) F
      (𝓝 (postV v p.1 p.2.val)) :=
    ((show Continuous (fun u : Vel => postV u p.1 p.2.val) by unfold postV; fun_prop).tendsto
      v).comp hV
  have hpost' (p : CollisionSpace) : Tendsto (fun i => postW (V i) p.1 p.2.val) F
      (𝓝 (postW v p.1 p.2.val)) :=
    ((show Continuous (fun u : Vel => postW u p.1 p.2.val) by unfold postW; fun_prop).tendsto
      v).comp hV
  unfold gain
  refine tendsto_integral_of_tail S hSm hSf (C := R * Cw * (R * Cw)) (fun i p => ?_)
    (fun p => ?_) ?_ (localCont_gain_integrable ht₀ hl hh ht.1 x v) ?_
  · rw [gainTerm_kappa, abs_mul]
    exact mul_le_mul (localCont_abs_le_const hh hW _ _ _) (localCont_abs_le_const hh hW _ _ _) (abs_nonneg _)
      (mul_nonneg hR (le_trans (W_pos 0 0 0).le (hW 0 0 0)))
  · simp only [gainTerm_kappa]
    exact (localCont_tendsto_slice hc ht hT hI hX (hpost p)).mul
      (localCont_tendsto_slice hc ht hT hI hX (hpost' p))
  · filter_upwards [hI] with i hi using localCont_gain_integrable ht₀ hl hh hi.1 (X i) (V i)
  · intro ε hε
    obtain ⟨n, hn, hnε⟩ := localCont_exists_nat_rpow_le (A := R * R * Cg)
      (by norm_num [δ] : (0 : ℝ) < 1 + δ) hε two_pos A
    refine ⟨n, ?_, (htail1 ht x v (by rw [hA]; linarith) hn).trans
      (ENNReal.ofReal_le_ofReal hnε)⟩
    filter_upwards [hI, hVA] with i hi hVi
    exact (htail1 hi (X i) (V i) hVi hn).trans (ENNReal.ofReal_le_ofReal hnε)


omit [F.IsCountablyGenerated] in
private theorem localCont_flight_tendsto (hT : Tendsto T F (𝓝 t)) (hX : Tendsto X F (𝓝 x))
    (hV : Tendsto V F (𝓝 v)) (u : ℝ) :
    Tendsto (fun i => flight (T i) u (X i) (V i)) F (𝓝 (flight t u x v)) :=
  hX.sub ((hT.sub_const u).smul hV)

/-- Dominated convergence for time integrals on the slab with a moving terminal time;
the focusing time is a null set. -/
private theorem localCont_slab_integral_tendsto {a : ℝ} (ha : 0 ≤ a)
    (ht : t ∈ Icc (0 : ℝ) 2) (hT : Tendsto T F (𝓝 t))
    (hI : ∀ᶠ i in F, T i ∈ Icc (0 : ℝ) 2)
    {Φ : ι → ℝ → ℝ} {g B : ℝ → ℝ}
    (hm : ∀ i, Measurable (Φ i))
    (hi : IntegrableOn B (Icc 0 2))
    (hb : ∀ᶠ i in F, ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 2), ‖Φ i u‖ ≤ B u)
    (hc : ∀ u ∈ Icc (0 : ℝ) 2, u ≠ 1 → Tendsto (fun i => Φ i u) F (𝓝 (g u))) :
    Tendsto (fun i => ∫ u in Icc a (T i), Φ i u) F (𝓝 (∫ u in Icc a t, g u)) := by
  let H := fun i => (Icc a (T i)).indicator (Φ i)
  let h := (Icc a t).indicator g
  have e {b : ℝ} (h' : b ≤ 2) (p : ℝ → ℝ) :
      (∫ u in Icc (0 : ℝ) 2, (Icc a b).indicator p u) = ∫ u in Icc a b, p u := by
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset
      (Icc_subset_Icc ha h')]
  have hlim : Tendsto (fun i => ∫ u in Icc (0 : ℝ) 2, H i u) F
      (𝓝 (∫ u in Icc (0 : ℝ) 2, h u)) := by
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun i =>
        (hm i).aestronglyMeasurable.indicator measurableSet_Icc) ?_ hi ?_
    · filter_upwards [hb] with i hbi
      filter_upwards [hbi] with u hu
      unfold H
      by_cases hmem : u ∈ Icc a (T i)
      · rw [indicator_of_mem hmem]
        exact hu
      · rw [indicator_of_notMem hmem, norm_zero]
        exact (norm_nonneg _).trans hu
    · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne t),
        ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with u hu hut hu1
      by_cases hau : a ≤ u
      · rcases lt_or_gt_of_ne hut with hlt | hgt
        · unfold h
          rw [indicator_of_mem (show u ∈ Icc a t from ⟨hau, hlt.le⟩)]
          refine (hc u hu hu1).congr' ?_
          filter_upwards [hT.eventually (lt_mem_nhds hlt)] with i hi'
          exact (indicator_of_mem (show u ∈ Icc a (T i) from ⟨hau, hi'.le⟩) _).symm
        · unfold h
          rw [indicator_of_notMem (show u ∉ Icc a t from fun h' => hgt.not_ge h'.2)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hT.eventually (gt_mem_nhds hgt)] with i hi'
          exact (indicator_of_notMem (show u ∉ Icc a (T i) from fun h' => hi'.not_ge h'.2) _).symm
      · have hnot (b : ℝ) : u ∉ Icc a b := fun h' => hau h'.1
        simp only [h, H, indicator_of_notMem (hnot _)]
        exact tendsto_const_nhds
  unfold h at hlim
  rw [e ht.2] at hlim
  exact hlim.congr' (hI.mono fun i hi' => e hi'.2 (Φ i))


/-- Continuity of the attenuation in the terminal variables. -/
private theorem localRescaled_attenuation_tendsto (ht₀ : 2 ≤ t₀) (hl : 0 < l) (hh : WBall (localSolWeight t₀ l) R h)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    {a : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (0 : ℝ) 2) (hT : Tendsto T F (𝓝 t))
    (hI : ∀ᶠ i in F, T i ∈ Icc (0 : ℝ) 2) (hX : Tendsto X F (𝓝 x)) (hV : Tendsto V F (𝓝 v)) :
    Tendsto (fun i => attenuation κ h a (T i) (X i) (V i)) F
      (𝓝 (attenuation κ h a t x v)) := by
  obtain ⟨Cd, hCd, hd⟩ := localSol_density_late
  have hR := localCont_radius_nonneg hh
  let G := fun i u => loss κ h u (flight (T i) u (X i) (V i)) (V i)
  let g := fun u => loss κ h u (flight t u x v) v
  have hm (i : ι) : Measurable (G i) := by
    have hp : Measurable fun s : ℝ => (s, flight (T i) s (X i) (V i), V i) := by
      unfold flight; fun_prop
    have hm := (BoltzmannBlowup.loss_measurable κ hh.1).comp hp
    simp only [Function.comp_def] at hm
    exact hm
  have hi : IntegrableOn (fun _ : ℝ => R * Cd) (Icc 0 2) := integrableOn_const (by simp)
  refine (localCont_slab_integral_tendsto (Φ := G) (g := g) ha ht hT hI hm hi ?_ ?_).neg.rexp
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have h1 := hh.loss_enorm hR u (flight (T i) u (X i) (V i)) (V i)
    have h3 : ‖G i u‖ₑ ≤ ENNReal.ofReal (R * Cd) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul hR]
      gcongr
      exact hd _ (localRescaled_time_ge ht₀ hl hu.1) _
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    rwa [Real.norm_eq_abs]
  · intro u hu _
    have := localRescaled_density_tendsto ht₀ hl hh hc hu (tendsto_const_nhds (x := u))
      (Eventually.of_forall fun _ => hu) (localCont_flight_tendsto hT hX hV u)
    simpa only [G, g, loss_kappa] using this

/-- Continuity of the integrated gain in the terminal variables. -/
private theorem localRescaled_integratedGain_tendsto (ht₀ : 2 ≤ t₀) (hl : 0 < l) (hh : WBall (localSolWeight t₀ l) R h)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (ht : t ∈ Icc (0 : ℝ) 2) (hT : Tendsto T F (𝓝 t))
    (hI : ∀ᶠ i in F, T i ∈ Icc (0 : ℝ) 2) (hX : Tendsto X F (𝓝 x)) (hV : Tendsto V F (𝓝 v)) :
    Tendsto (fun i => integratedGain κ h (T i) (X i) (V i)) F
      (𝓝 (integratedGain κ h t x v)) := by
  obtain ⟨Cg, hCg, hg⟩ := localSol_gain_late
  have hR := localCont_radius_nonneg hh
  have hi : IntegrableOn (fun _ : ℝ => R * R * Cg) (Icc 0 2) := integrableOn_const (by simp)
  unfold integratedGain
  refine localCont_slab_integral_tendsto le_rfl ht hT hI ?_ hi ?_ ?_
  · intro i
    have ha := (attenuation_measurable κ hh.1).comp
      (show Measurable (fun u : ℝ => (u, T i, X i, V i)) by fun_prop)
    have hg' := (BoltzmannBlowup.gain_measurable κ hh.1 hh.1).comp
      (show Measurable (fun u : ℝ => (u, flight (T i) u (X i) (V i), V i)) by
        unfold flight; fun_prop)
    exact ha.mul hg'
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    set y := flight (T i) u (X i) (V i)
    have hA0 := (attenuation_pos κ h u (T i) (X i) (V i)).le
    have hA1 := hh.attenuation_le_one u (T i) (X i) (V i)
    have hP : P (V i) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (localCont_one_le_bracket _) (by norm_num [δ])
    have h3 : ‖gain κ h h u y (V i)‖ₑ ≤ ENNReal.ofReal (R * R * Cg) := by
      refine (hh.gain_enorm (fun _ _ _ => W_pos _ _ _) hR u y (V i)).trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hR hR)]
      gcongr
      refine (hg _ (localRescaled_time_ge ht₀ hl hu.1) (l • y) (V i)).trans (ENNReal.ofReal_le_ofReal ?_)
      calc Cg * P (V i) ≤ Cg * 1 := by gcongr
        _ = _ := mul_one _
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity),
      ← Real.norm_eq_abs] at h3
    rw [norm_mul, Real.norm_of_nonneg hA0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hA1).trans h3
  · intro u hu _
    exact (localRescaled_attenuation_tendsto ht₀ hl hh hc hu.1 ht hT hI hX hV).mul
      (localRescaled_gain_tendsto ht₀ hl hh hc hu (tendsto_const_nhds (x := u))
        (Eventually.of_forall fun _ => hu) (localCont_flight_tendsto hT hX hV u) hV)

end Ball

/-- The slab map of a continuous datum sends continuous densities of the rescaled weighted
ball to continuous densities. -/
theorem localRescaled_slabMap_continuousOn {t₀ l R : ℝ} {h : Gas} (ht₀ : 2 ≤ t₀) (hl : 0 < l)
    {a : Vel → Vel → ℝ} (ha : Continuous (fun z : Vel × Vel => a z.1 z.2))
    (hh : WBall (localSolWeight t₀ l) R h)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Vel × Vel => slabMap a h p.1 p.2.1 p.2.2)
      (Icc 0 2 ×ˢ univ) := by
  intro p hp
  obtain ⟨t, x, v⟩ := p
  have ht : t ∈ Icc (0 : ℝ) 2 := hp.1
  have hT : Tendsto (fun q : ℝ × Vel × Vel => q.1) (𝓝[Icc (0 : ℝ) 2 ×ˢ univ] (t, x, v)) (𝓝 t) :=
    (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds
  have hX : Tendsto (fun q : ℝ × Vel × Vel => q.2.1) (𝓝[Icc (0 : ℝ) 2 ×ˢ univ] (t, x, v))
      (𝓝 x) := ((continuous_fst.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have hV : Tendsto (fun q : ℝ × Vel × Vel => q.2.2) (𝓝[Icc (0 : ℝ) 2 ×ˢ univ] (t, x, v))
      (𝓝 v) := ((continuous_snd.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have hI : ∀ᶠ q in 𝓝[Icc (0 : ℝ) 2 ×ˢ univ] (t, x, v), q.1 ∈ Icc (0 : ℝ) 2 :=
    eventually_mem_nhdsWithin.mono fun q hq => hq.1
  have hd : Tendsto (fun q : ℝ × Vel × Vel => a (q.2.1 - q.1 • q.2.2) q.2.2)
      (𝓝[Icc (0 : ℝ) 2 ×ˢ univ] (t, x, v)) (𝓝 (a (x - t • v) v)) :=
    (ha.tendsto (x - t • v, v)).comp ((hX.sub (hT.smul hV)).prodMk_nhds hV)
  have hlim := ((localRescaled_attenuation_tendsto ht₀ hl hh hc le_rfl ht hT hI hX hV).mul hd).add
    (localRescaled_integratedGain_tendsto ht₀ hl hh hc ht hT hI hX hV)
  show Tendsto _ _ (𝓝 (slabMap a h t x v))
  rw [slabMap_eq _ _ ht x v]
  refine hlim.congr' ?_
  filter_upwards [hI] with q hq
  exact (slabMap_eq _ _ hq _ _).symm

namespace LocalSolSetup

variable {d A M Cd Cg t₀ l : ℝ} {f₀ : Vel → Vel → ℝ}

/-- The rescaled solution is continuous on `[0,2] × ℝ⁶`: its Picard iterates are continuous
and converge uniformly, since `W` is bounded. -/
private theorem localRescaled_scaled_continuousOn (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) :
    ContinuousOn (fun p : ℝ × Vel × Vel => localSolScaled l f₀ p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ) := by
  have hcont (n : ℕ) : ContinuousOn (fun p : ℝ × Vel × Vel =>
      picard (slabMap (localSolDatum l f₀)) n p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ) := by
    induction n with
    | zero => exact continuousOn_const
    | succ n ih =>
      exact localRescaled_slabMap_continuousOn hs.ht₀ hs.hl hs.localSolDatum_continuous (hs.localRescaled_iter_ball n) ih
  obtain ⟨-, hrate⟩ := hs.localRescaled_iter_spec
  obtain ⟨C, hC, hW⟩ := W_bounded
  have hR : 0 ≤ 2 * (l * A * d) := by have := hs.amp_pos; positivity
  have hu : TendstoUniformly (fun n (p : ℝ × Vel × Vel) =>
      picard (slabMap (localSolDatum l f₀)) n p.1 p.2.1 p.2.2)
      (fun p => localSolScaled l f₀ p.1 p.2.1 p.2.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => 2 * (2 * (l * A * d)) * (1 / 2 : ℝ) ^ n * C) atTop
        (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (2 * (2 * (l * A * d)))).mul_const C
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn p
    rw [dist_comm, Real.dist_eq]
    refine lt_of_le_of_lt ((hrate n p.1 p.2.1 p.2.2).trans ?_) hn
    exact mul_le_mul_of_nonneg_left (hW _ _ _) (by positivity)
  exact hu.tendstoUniformlyOn.continuousOn (Eventually.of_forall hcont).frequently

/-- The local solution is continuous on `[t₀, t₀ + 2l] × ℝ⁶`. -/
theorem localRescaled_continuousOn (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) :
    ContinuousOn (fun p : ℝ × Vel × Vel => localSolution t₀ l f₀ p.1 p.2.1 p.2.2)
      (Icc t₀ (t₀ + 2 * l) ×ˢ univ) := by
  have hl := hs.hl
  have hmap : MapsTo (fun p : ℝ × Vel × Vel => ((p.1 - t₀) / l, l⁻¹ • p.2.1, p.2.2))
      (Icc t₀ (t₀ + 2 * l) ×ˢ univ) (Icc 0 2 ×ˢ univ) := fun p hp =>
    ⟨⟨div_nonneg (by linarith [hp.1.1]) hl.le, (div_le_iff₀ hl).mpr (by linarith [hp.1.2])⟩,
      mem_univ _⟩
  have hc : Continuous (fun p : ℝ × Vel × Vel => ((p.1 - t₀) / l, l⁻¹ • p.2.1, p.2.2)) := by
    fun_prop
  exact continuousOn_const.mul (hs.localRescaled_scaled_continuousOn.comp hc.continuousOn hmap)

end LocalSolSetup

end BoltzmannBlowup.Torus
