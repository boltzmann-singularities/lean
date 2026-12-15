module

public import BoltzmannBlowup.Torus.Conservation.VelocityTail

/-!
# Continuity of the slab map

The continuity statements of §2.3 and §2.4. For a density `h` of the weighted
ball which is continuous on `[0,2] × ℝ⁶` the density and the gain are
continuous away from `t = 1`: on a bounded set of velocities the integrands
are bounded, and the tails are uniformly small by `density_tail` and
`gain_tail`. The time integrals in the positive map `eq:map` (2.7) are then
continuous by dominated convergence with the majorants `K` and `K²` of
`eq:plane` (2.4) and `eq:gain` (2.6). Hence the slab map preserves
continuity, and the right side of `eq:boltz` (1.1) is continuous before the
focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

private theorem one_le_bracket (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

private theorem norm_le_bracket (v : Vel) : ‖v‖ ≤ bracket v :=
  Real.le_sqrt_of_sq_le (by linarith)

/-- The weight `W` is bounded. -/
theorem W_bounded : ∃ C : ℝ, 0 < C ∧ ∀ t x v, W t x v ≤ C := by
  obtain ⟨C, hC, hH⟩ := H_le
  refine ⟨C + 1, by positivity, fun t x v => ?_⟩
  have hB : B v ≤ 1 := profile_le_one κ v
  have hP : P v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) (by norm_num [δ])
  have := hH t x v
  unfold W
  nlinarith

/-- Velocity slices of `W` are integrable away from the focus. -/
theorem W_slice_integrable {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (h1 : t ≠ 1) (x : Vel) :
    Integrable (W t x) := by
  obtain ⟨C, -, hd⟩ := density_estimate
  refine ⟨(W_slice_measurable t x).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => (W_pos t x w).le)]
  exact (hd t ht h1 x).trans_lt ENNReal.ofReal_lt_top

/-! ### Truncation -/

/-- Convergence of integrals of uniformly bounded functions with uniformly small tails. -/
theorem tendsto_integral_of_tail {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] {F : ι → α → ℝ} {f : α → ℝ}
    (S : ℕ → Set α) (hS : ∀ n, MeasurableSet (S n)) (hSf : ∀ n, μ (S n) < ∞) {C : ℝ}
    (hb : ∀ i a, |F i a| ≤ C)
    (hlim : ∀ a, Tendsto (fun i => F i a) l (𝓝 (f a)))
    (hFi : ∀ᶠ i in l, Integrable (F i) μ) (hfi : Integrable f μ)
    (htail : ∀ ε > 0, ∃ n, (∀ᶠ i in l, ∫⁻ a in (S n)ᶜ, ‖F i a‖ₑ ∂μ ≤ ENNReal.ofReal ε) ∧
      ∫⁻ a in (S n)ᶜ, ‖f a‖ₑ ∂μ ≤ ENNReal.ofReal ε) :
    Tendsto (fun i => ∫ a, F i a ∂μ) l (𝓝 (∫ a, f a ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hFt, hft⟩ := htail (ε / 3) (by positivity)
  have _ : IsFiniteMeasure (μ.restrict (S n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hSf n⟩
  have hdom : Tendsto (fun i => ∫ a in S n, F i a ∂μ) l (𝓝 (∫ a in S n, f a ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrable_const C) (Eventually.of_forall hlim)
    · filter_upwards [hFi] with i hi using hi.aestronglyMeasurable.restrict
    · exact Eventually.of_forall fun i => Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs]; exact hb i a
  have hev := (Metric.tendsto_nhds.mp hdom) (ε / 3) (by positivity)
  have habs (g : α → ℝ) (h : ∫⁻ a in (S n)ᶜ, ‖g a‖ₑ ∂μ ≤ ENNReal.ofReal (ε / 3)) :
      |∫ a in (S n)ᶜ, g a ∂μ| ≤ ε / 3 := by
    have h' := (eNorm_integral_le_lintegral_eNorm g).trans h
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
  filter_upwards [hev, hFt, hFi] with i hi hti hii
  rw [← integral_add_compl (hS n) hii, ← integral_add_compl (hS n) hfi, Real.dist_eq]
  rw [Real.dist_eq] at hi
  have h1 := abs_le.mp (habs _ hti)
  have h2 := abs_le.mp (habs _ hft)
  have h3 := abs_lt.mp hi
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ### Densities of the weighted ball -/

variable {R : ℝ} {h : Gas}

private theorem WBall.radius_nonneg (hh : WBall W R h) : 0 ≤ R := by
  have h0 := (hh.2 0 0 0).1.trans (hh.2 0 0 0).2
  exact nonneg_of_mul_nonneg_left h0 (W_pos 0 0 0)

private theorem WBall.abs_le_const (hh : WBall W R h) {Cw : ℝ} (hW : ∀ t x v, W t x v ≤ Cw)
    (t : ℝ) (x v : Vel) : |h t x v| ≤ R * Cw := by
  rw [abs_of_nonneg (hh.2 t x v).1]
  exact (hh.2 t x v).2.trans (mul_le_mul_of_nonneg_left (hW t x v) hh.radius_nonneg)

private theorem WBall.slice_meas (hh : WBall W R h) (s : ℝ) (y : Vel) : Measurable (h s y) :=
  hh.1.comp (show Measurable (fun w : Vel => (s, y, w)) by fun_prop)

private theorem WBall.slice_integrable (hh : WBall W R h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2)
    (h1 : s ≠ 1) (y : Vel) : Integrable (h s y) :=
  ((W_slice_integrable hs h1 y).const_mul R).mono' (hh.slice_meas s y).aestronglyMeasurable
    (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh.2 s y w).1]; exact (hh.2 s y w).2)

private theorem gainTerm_slice_meas (hh : WBall W R h) (s : ℝ) (y v : Vel) :
    Measurable (gainTerm κ (h s y) (h s y) v) := by
  have e : gainTerm κ (h s y) (h s y) v =
      fun p => h s y (postV v p.1 p.2.val) * h s y (postW v p.1 p.2.val) :=
    funext fun p => gainTerm_kappa _ _ _ _
  rw [e]
  have h1 : Measurable (fun p : CollisionSpace => postV v p.1 p.2.val) := by
    unfold postV; fun_prop
  have h2 : Measurable (fun p : CollisionSpace => postW v p.1 p.2.val) := by
    unfold postW; fun_prop
  exact ((hh.slice_meas s y).comp h1).mul ((hh.slice_meas s y).comp h2)

private theorem WBall.gain_integrable (hh : WBall W R h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2)
    (h1 : s ≠ 1) (y v : Vel) : Integrable (gainTerm κ (h s y) (h s y) v) collisionMeasure := by
  obtain ⟨Cg, -, hg⟩ := gain_estimate
  refine ⟨(gainTerm_slice_meas hh s y v).aestronglyMeasurable, ?_⟩
  change ∫⁻ p, ‖gainTerm κ (h s y) (h s y) v p‖ₑ ∂collisionMeasure < ⊤
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := R * R))
    ((hg s hs h1 y v).trans_lt ENNReal.ofReal_lt_top))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (mul_nonneg hh.radius_nonneg
    hh.radius_nonneg), gainTerm_kappa]
  have h₁ := hh.2 s y (postV v p.1 p.2.val)
  have h₂ := hh.2 s y (postW v p.1 p.2.val)
  rw [abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul h₁.2 h₂.2 h₂.1
    ((mul_nonneg hh.radius_nonneg (W_pos _ _ _).le))).trans_eq (by ring))

private theorem K_eventually_le {ι : Type*} {l : Filter ι} {T : ι → ℝ} {t : ℝ} (h1 : t ≠ 1)
    (hT : Tendsto T l (𝓝 t)) : ∀ᶠ i in l, K (T i) ≤ K t + 1 := by
  have hc : ContinuousAt K t := by
    have h0 : |1 - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h1))
    exact ((continuous_const.sub continuous_id).abs.continuousAt).rpow_const (Or.inl h0)
  exact ((hc.tendsto.comp hT).eventually (gt_mem_nhds (show K t < K t + 1 by linarith))).mono
    fun _ h => h.le

/-- A sequence of reals with `n^{-e} → 0`. -/
private theorem exists_nat_rpow_le {e A ε c : ℝ} (he : 0 < e) (hε : 0 < ε) (hc : 0 < c)
    (B : ℝ) : ∃ n : ℕ, B < n ∧ A * (((n : ℝ) - B) / c) ^ (-e) ≤ ε := by
  have h1 : Tendsto (fun n : ℕ => A * (((n : ℝ) - B) / c) ^ (-e)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop he).comp
      ((tendsto_atTop_add_const_right _ (-B) tendsto_natCast_atTop_atTop).atTop_div_const
        hc)).const_mul A
    simpa [sub_eq_add_neg] using this
  obtain ⟨n, hn1, hn2⟩ := ((h1.eventually (ge_mem_nhds hε)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B))).exists
  exact ⟨n, hn2, hn1⟩

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {T : ι → ℝ} {X V : ι → Vel} {t : ℝ} {x v : Vel}

omit [l.IsCountablyGenerated] in
private theorem tendsto_slice (hc : ContinuousOn (fun p : ℝ × Vel × Vel =>
      h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (ht : t ∈ Icc (0 : ℝ) 2) (hT : Tendsto T l (𝓝 t)) (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) 2)
    (hX : Tendsto X l (𝓝 x)) {W' : ι → Vel} {w : Vel} (hW : Tendsto W' l (𝓝 w)) :
    Tendsto (fun i => h (T i) (X i) (W' i)) l (𝓝 (h t x w)) :=
  (hc (t, x, w) ⟨ht, mem_univ _⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hT.prodMk_nhds (hX.prodMk_nhds hW),
      hI.mono fun _ hi => ⟨hi, mem_univ _⟩⟩)

/-- Continuity of the density away from the focus. -/
theorem WBall.density_tendsto (hh : WBall W R h)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (ht : t ∈ Icc (0 : ℝ) 2) (h1 : t ≠ 1) (hT : Tendsto T l (𝓝 t))
    (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) 2) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => ∫ w, h (T i) (X i) w) l (𝓝 (∫ w, h t x w)) := by
  obtain ⟨Cw, -, hW⟩ := W_bounded
  obtain ⟨Cd, hCd, hd⟩ := density_tail
  have hR := hh.radius_nonneg
  have hne : ∀ᶠ i in l, T i ≠ 1 := hT.eventually_ne h1
  have hK := K_eventually_le h1 hT
  -- the tail bound on one slice
  have htail1 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) (hs1 : s ≠ 1) (hKs : K s ≤ K t + 1) (y : Vel)
      {n : ℕ} (hn : 0 < (n : ℝ)) :
      ∫⁻ a in (Metric.closedBall (0 : Vel) n)ᶜ, ‖h s y a‖ₑ ≤
        ENNReal.ofReal (R * Cd * (K t + 1) * (((n : ℝ) - 0) / 1) ^ (-δ)) := by
    calc ∫⁻ a in (Metric.closedBall (0 : Vel) n)ᶜ, ‖h s y a‖ₑ
        ≤ ∫⁻ a in (Metric.closedBall (0 : Vel) n)ᶜ, ENNReal.ofReal R * fastPart s y n a := by
          refine setLIntegral_mono' measurableSet_closedBall.compl fun a ha => ?_
          have hna : (n : ℝ) ≤ bracket a := by
            have : (n : ℝ) < ‖a‖ := by simpa using ha
            exact this.le.trans (norm_le_bracket a)
          unfold fastPart
          rw [indicator_of_mem (show a ∈ {u : Vel | (n : ℝ) ≤ bracket u} from hna),
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh.2 s y a).1, ← ENNReal.ofReal_mul hR]
          exact ENNReal.ofReal_le_ofReal (hh.2 s y a).2
      _ ≤ ∫⁻ a, ENNReal.ofReal R * fastPart s y n a := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal R * ∫⁻ a, fastPart s y n a := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal R * ENNReal.ofReal (Cd * K s * (n : ℝ) ^ (-δ)) := by
          gcongr; exact hd s hs hs1 y n hn
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hR, sub_zero, div_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have : Cd * K s * (n : ℝ) ^ (-δ) ≤ Cd * (K t + 1) * (n : ℝ) ^ (-δ) := by gcongr
          calc R * (Cd * K s * (n : ℝ) ^ (-δ)) ≤ R * (Cd * (K t + 1) * (n : ℝ) ^ (-δ)) := by
                gcongr
            _ = _ := by ring
  refine tendsto_integral_of_tail (fun n : ℕ => Metric.closedBall (0 : Vel) n)
    (fun _ => measurableSet_closedBall) (fun _ => measure_closedBall_lt_top)
    (hb := fun i a => hh.abs_le_const hW (T i) (X i) a)
    (fun a => tendsto_slice hc ht hT hI hX tendsto_const_nhds) ?_
    (hh.slice_integrable ht h1 x) ?_
  · filter_upwards [hI, hne] with i hi hi1 using hh.slice_integrable hi hi1 (X i)
  · intro ε hε
    obtain ⟨n, hn, hnε⟩ := exists_nat_rpow_le (A := R * Cd * (K t + 1)) (by norm_num [δ] :
      (0 : ℝ) < δ) hε one_pos 0
    refine ⟨n, ?_, (htail1 ht h1 (by linarith) x hn).trans (ENNReal.ofReal_le_ofReal hnε)⟩
    filter_upwards [hI, hne, hK] with i hi hi1 hKi
    exact (htail1 hi hi1 hKi (X i) hn).trans (ENNReal.ofReal_le_ofReal hnε)

/-- Continuity of the gain away from the focus. -/
theorem WBall.gain_tendsto (hh : WBall W R h)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (ht : t ∈ Icc (0 : ℝ) 2) (h1 : t ≠ 1) (hT : Tendsto T l (𝓝 t))
    (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) 2) (hX : Tendsto X l (𝓝 x)) (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => gain κ h h (T i) (X i) (V i)) l (𝓝 (gain κ h h t x v)) := by
  obtain ⟨Cw, -, hW⟩ := W_bounded
  obtain ⟨Cg, hCg, hg⟩ := gain_tail
  have hR := hh.radius_nonneg
  have hne : ∀ᶠ i in l, T i ≠ 1 := hT.eventually_ne h1
  have hK := K_eventually_le h1 hT
  set A := ‖v‖ + 1 with hA
  have hVA : ∀ᶠ i in l, ‖V i‖ ≤ A :=
    (hV.norm.eventually (gt_mem_nhds (show ‖v‖ < A by rw [hA]; linarith))).mono fun _ h => h.le
  let S : ℕ → Set CollisionSpace := fun n => Prod.fst ⁻¹' Metric.closedBall (0 : Vel) n
  have hSm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_closedBall.preimage measurable_fst
  have hSf : ∀ n, collisionMeasure (S n) < ∞ := by
    intro n
    have : S n = Metric.closedBall (0 : Vel) n ×ˢ univ := by ext p; simp [S]
    rw [this, collisionMeasure, Measure.prod_prod, smul_apply, smul_eq_mul]
    refine ENNReal.mul_lt_top measure_closedBall_lt_top (ENNReal.mul_lt_top ?_ (measure_lt_top _ _))
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))
  -- the tail bound on one slice
  have htail1 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) (hs1 : s ≠ 1) (hKs : K s ≤ K t + 1) (y w : Vel)
      (hw : ‖w‖ ≤ A) {n : ℕ} (hn : A < n) :
      ∫⁻ p in (S n)ᶜ, ‖gainTerm κ (h s y) (h s y) w p‖ₑ ∂collisionMeasure ≤
        ENNReal.ofReal (R * R * Cg * (K t + 1) ^ 2 * (((n : ℝ) - A) / 2) ^ (-(1 + δ))) := by
    set r := ((n : ℝ) - A) / 2 with hr
    have hr0 : 0 < r := by rw [hr]; linarith
    calc ∫⁻ p in (S n)ᶜ, ‖gainTerm κ (h s y) (h s y) w p‖ₑ ∂collisionMeasure
        ≤ ∫⁻ p in (S n)ᶜ, ENNReal.ofReal (R * R) *
            tailProd s y r (postV w p.1 p.2.val) (postW w p.1 p.2.val) ∂collisionMeasure := by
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
            have h2' := norm_le_bracket (postV w p.1 p.2.val)
            have h3' := norm_le_bracket (postW w p.1 p.2.val)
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
            ((mul_nonneg hR (W_pos _ _ _).le))).trans_eq (by ring))
      _ ≤ ∫⁻ p, ENNReal.ofReal (R * R) *
            tailProd s y r (postV w p.1 p.2.val) (postW w p.1 p.2.val) ∂collisionMeasure :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (R * R) * ∫⁻ p,
            tailProd s y r (postV w p.1 p.2.val) (postW w p.1 p.2.val) ∂collisionMeasure :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (R * R) * ENNReal.ofReal (Cg * K s ^ 2 * r ^ (-(1 + δ))) := by
          gcongr; exact hg s hs hs1 y w r hr0
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hR hR)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hKs0 := K_nonneg s
          have : Cg * K s ^ 2 * r ^ (-(1 + δ)) ≤ Cg * (K t + 1) ^ 2 * r ^ (-(1 + δ)) := by
            gcongr
          calc R * R * (Cg * K s ^ 2 * r ^ (-(1 + δ)))
              ≤ R * R * (Cg * (K t + 1) ^ 2 * r ^ (-(1 + δ))) := by gcongr
            _ = _ := by ring
  have hpost (p : CollisionSpace) : Tendsto (fun i => postV (V i) p.1 p.2.val) l
      (𝓝 (postV v p.1 p.2.val)) :=
    ((show Continuous (fun u : Vel => postV u p.1 p.2.val) by unfold postV; fun_prop).tendsto
      v).comp hV
  have hpost' (p : CollisionSpace) : Tendsto (fun i => postW (V i) p.1 p.2.val) l
      (𝓝 (postW v p.1 p.2.val)) :=
    ((show Continuous (fun u : Vel => postW u p.1 p.2.val) by unfold postW; fun_prop).tendsto
      v).comp hV
  unfold gain
  refine tendsto_integral_of_tail S hSm hSf (C := R * Cw * (R * Cw)) (fun i p => ?_)
    (fun p => ?_) ?_ (hh.gain_integrable ht h1 x v) ?_
  · rw [gainTerm_kappa, abs_mul]
    exact mul_le_mul (hh.abs_le_const hW _ _ _) (hh.abs_le_const hW _ _ _) (abs_nonneg _)
      (mul_nonneg hR (le_trans (W_pos 0 0 0).le (hW 0 0 0)))
  · simp only [gainTerm_kappa]
    exact (tendsto_slice hc ht hT hI hX (hpost p)).mul (tendsto_slice hc ht hT hI hX (hpost' p))
  · filter_upwards [hI, hne] with i hi hi1 using hh.gain_integrable hi hi1 (X i) (V i)
  · intro ε hε
    obtain ⟨n, hn, hnε⟩ := exists_nat_rpow_le (A := R * R * Cg * (K t + 1) ^ 2)
      (by norm_num [δ] : (0 : ℝ) < 1 + δ) hε two_pos A
    refine ⟨n, ?_, (htail1 ht h1 (by linarith) x v (by rw [hA]; linarith) hn).trans
      (ENNReal.ofReal_le_ofReal hnε)⟩
    filter_upwards [hI, hne, hK, hVA] with i hi hi1 hKi hVi
    exact (htail1 hi hi1 hKi (X i) (V i) hVi hn).trans (ENNReal.ofReal_le_ofReal hnε)

/-! ### Time integrals -/

omit [l.IsCountablyGenerated] in
private theorem flight_tendsto (hT : Tendsto T l (𝓝 t)) (hX : Tendsto X l (𝓝 x))
    (hV : Tendsto V l (𝓝 v)) (u : ℝ) :
    Tendsto (fun i => flight (T i) u (X i) (V i)) l (𝓝 (flight t u x v)) :=
  hX.sub ((hT.sub_const u).smul hV)

/-- Dominated convergence for time integrals on the slab with a moving terminal time;
the focusing time is a null set. -/
private theorem slab_integral_tendsto {a : ℝ} (ha : 0 ≤ a)
    (ht : t ∈ Icc (0 : ℝ) 2) (hT : Tendsto T l (𝓝 t))
    (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) 2)
    {F : ι → ℝ → ℝ} {g B : ℝ → ℝ}
    (hm : ∀ i, Measurable (F i))
    (hi : IntegrableOn B (Icc 0 2))
    (hb : ∀ᶠ i in l, ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 2), ‖F i u‖ ≤ B u)
    (hc : ∀ u ∈ Icc (0 : ℝ) 2, u ≠ 1 → Tendsto (fun i => F i u) l (𝓝 (g u))) :
    Tendsto (fun i => ∫ u in Icc a (T i), F i u) l (𝓝 (∫ u in Icc a t, g u)) := by
  let H := fun i => (Icc a (T i)).indicator (F i)
  let h := (Icc a t).indicator g
  have e {b : ℝ} (h' : b ≤ 2) (p : ℝ → ℝ) :
      (∫ u in Icc (0 : ℝ) 2, (Icc a b).indicator p u) = ∫ u in Icc a b, p u := by
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset
      (Icc_subset_Icc ha h')]
  have hlim : Tendsto (fun i => ∫ u in Icc (0 : ℝ) 2, H i u) l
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
  exact hlim.congr' (hI.mono fun i hi' => e hi'.2 (F i))

/-- Continuity of the attenuation in the terminal variables, through the focus. -/
theorem WBall.attenuation_tendsto' (hh : WBall W R h)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    {a : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (0 : ℝ) 2) (hT : Tendsto T l (𝓝 t))
    (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) 2) (hX : Tendsto X l (𝓝 x)) (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => attenuation κ h a (T i) (X i) (V i)) l
      (𝓝 (attenuation κ h a t x v)) := by
  obtain ⟨Cd, hCd, hd⟩ := density_estimate
  have hR := hh.radius_nonneg
  let F := fun i u => loss κ h u (flight (T i) u (X i) (V i)) (V i)
  let g := fun u => loss κ h u (flight t u x v) v
  have hm (i : ι) : Measurable (F i) := by
    have hp : Measurable fun s : ℝ => (s, flight (T i) s (X i) (V i), V i) := by
      unfold flight; fun_prop
    have hm := (BoltzmannBlowup.loss_measurable κ hh.1).comp hp
    simp only [Function.comp_def] at hm
    exact hm
  have hi : IntegrableOn (fun u => R * (Cd * K u)) (Icc 0 2) :=
    (K_integrableOn.const_mul Cd).const_mul R
  refine (slab_integral_tendsto (F := F) (g := g) ha ht hT hI hm hi ?_ ?_).neg.rexp
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with u hu hu1
    have h1 := hh.loss_enorm hR u (flight (T i) u (X i) (V i)) (V i)
    have h3 : ‖F i u‖ₑ ≤ ENNReal.ofReal (R * (Cd * K u)) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul hR]
      gcongr
      exact hd u hu hu1 _
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff
      (by have := K_nonneg u; positivity)] at h3
    rwa [Real.norm_eq_abs]
  · intro u hu hne
    have := hh.density_tendsto hc hu hne (tendsto_const_nhds (x := u))
      (Eventually.of_forall fun _ => hu) (flight_tendsto hT hX hV u)
    simpa only [F, g, loss_kappa] using this

/-- Continuity of the integrated gain in the terminal variables, through the focus. -/
theorem WBall.integratedGain_tendsto' (hh : WBall W R h)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (ht : t ∈ Icc (0 : ℝ) 2) (hT : Tendsto T l (𝓝 t))
    (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) 2) (hX : Tendsto X l (𝓝 x)) (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => integratedGain κ h (T i) (X i) (V i)) l
      (𝓝 (integratedGain κ h t x v)) := by
  obtain ⟨Cg, hCg, hg⟩ := gain_estimate
  have hR := hh.radius_nonneg
  have hi : IntegrableOn (fun u => R * R * (Cg * K u ^ 2)) (Icc 0 2) :=
    (K_sq_integrableOn.const_mul Cg).const_mul (R * R)
  unfold integratedGain
  refine slab_integral_tendsto le_rfl ht hT hI ?_ hi ?_ ?_
  · intro i
    have ha := (attenuation_measurable κ hh.1).comp
      (show Measurable (fun u : ℝ => (u, T i, X i, V i)) by fun_prop)
    have hg' := (BoltzmannBlowup.gain_measurable κ hh.1 hh.1).comp
      (show Measurable (fun u : ℝ => (u, flight (T i) u (X i) (V i), V i)) by
        unfold flight; fun_prop)
    exact ha.mul hg'
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with u hu hu1
    set y := flight (T i) u (X i) (V i)
    have hA0 := (attenuation_pos κ h u (T i) (X i) (V i)).le
    have hA1 := hh.attenuation_le_one u (T i) (X i) (V i)
    have hP : P (V i) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by norm_num [δ])
    have h3 : ‖gain κ h h u y (V i)‖ₑ ≤ ENNReal.ofReal (R * R * (Cg * K u ^ 2)) := by
      refine (hh.gain_enorm W_pos hR u y (V i)).trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hR hR)]
      gcongr
      refine (hg u hu hu1 y (V i)).trans (ENNReal.ofReal_le_ofReal ?_)
      have := K_nonneg u
      calc Cg * K u ^ 2 * P (V i) ≤ Cg * K u ^ 2 * 1 := by gcongr
        _ = _ := mul_one _
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff
      (by have := K_nonneg u; positivity), ← Real.norm_eq_abs] at h3
    rw [norm_mul, Real.norm_of_nonneg hA0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hA1).trans h3
  · intro u hu hne
    exact (hh.attenuation_tendsto' hc hu.1 ht hT hI hX hV).mul
      (hh.gain_tendsto hc hu hne (tendsto_const_nhds (x := u))
        (Eventually.of_forall fun _ => hu) (flight_tendsto hT hX hV u) hV)

/-! ### Continuity of the slab map and of the right side -/

/-- The slab map sends continuous densities of a weighted ball to continuous densities. -/
theorem slabMap_continuousOn {d : ℝ} (hh : WBall W R h)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Vel × Vel => slabMap (datum d) h p.1 p.2.1 p.2.2)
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
  have hd : Tendsto (fun q : ℝ × Vel × Vel => datum d (q.2.1 - q.1 • q.2.2) q.2.2)
      (𝓝[Icc (0 : ℝ) 2 ×ˢ univ] (t, x, v)) (𝓝 (datum d (x - t • v) v)) :=
    ((datum_continuous d).tendsto (x - t • v, v)).comp ((hX.sub (hT.smul hV)).prodMk_nhds hV)
  have hlim := ((hh.attenuation_tendsto' hc le_rfl ht hT hI hX hV).mul hd).add
    (hh.integratedGain_tendsto' hc ht hT hI hX hV)
  show Tendsto _ _ (𝓝 (slabMap (datum d) h t x v))
  rw [slabMap_eq _ _ ht x v]
  refine hlim.congr' ?_
  filter_upwards [hI] with q hq
  exact (slabMap_eq _ _ hq _ _).symm

/-- The right side of (1.1) is continuous before the focus for continuous densities of a
weighted ball. -/
theorem collisionRhs_continuousOn (hh : WBall W R h)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => h p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Vel × Vel => collisionRhs κ h p.1 p.2.1 p.2.2)
      (Ico 0 1 ×ˢ univ) := by
  intro p hp
  obtain ⟨t, x, v⟩ := p
  have ht1 : t ∈ Ico (0 : ℝ) 1 := hp.1
  have ht : t ∈ Icc (0 : ℝ) 2 := ⟨ht1.1, by linarith [ht1.2]⟩
  have hne : t ≠ 1 := ht1.2.ne
  have hT : Tendsto (fun q : ℝ × Vel × Vel => q.1) (𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t, x, v)) (𝓝 t) :=
    (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds
  have hX : Tendsto (fun q : ℝ × Vel × Vel => q.2.1) (𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t, x, v))
      (𝓝 x) := ((continuous_fst.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have hV : Tendsto (fun q : ℝ × Vel × Vel => q.2.2) (𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t, x, v))
      (𝓝 v) := ((continuous_snd.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have hI : ∀ᶠ q in 𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t, x, v), q.1 ∈ Icc (0 : ℝ) 2 :=
    eventually_mem_nhdsWithin.mono fun q hq => ⟨hq.1.1, by linarith [hq.1.2]⟩
  have hsub : Ico (0 : ℝ) 1 ×ˢ (univ : Set (Vel × Vel)) ⊆ Icc 0 2 ×ˢ univ :=
    prod_mono (fun u hu => ⟨hu.1, by linarith [hu.2]⟩) subset_rfl
  have hh' : Tendsto (fun q : ℝ × Vel × Vel => h q.1 q.2.1 q.2.2)
      (𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t, x, v)) (𝓝 (h t x v)) :=
    (hc (t, x, v) ⟨ht, mem_univ _⟩).mono hsub
  have hloss := hh.density_tendsto hc ht hne hT hI hX
  have hgain := hh.gain_tendsto hc ht hne hT hI hX hV
  show Tendsto _ _ _
  simpa only [collisionRhs, loss_kappa] using hgain.sub (hh'.mul hloss)

end BoltzmannBlowup.Torus
