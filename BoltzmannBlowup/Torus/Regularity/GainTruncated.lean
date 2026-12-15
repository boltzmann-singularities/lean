module

public import BoltzmannBlowup.Torus.Regularity.Gain
public import BoltzmannBlowup.Torus.Regularity.BilinearLoss
public import BoltzmannBlowup.Torus.Regularity.OrderZero
public import BoltzmannBlowup.Torus.Regularity.Limit

/-!
# The truncated bilinear gain and its limit (§3.2, `eq:dergain`)

The bilinear gain `Q⁺(h,l)` is truncated smoothly in the relative velocity,
`gainDerivTrunc h l n = ∫ χ_n(w - v) h(v') l(w')`, with the cutoff `gainRegCut n`
of `Torus/Regularity/DistantGain.lean`. This file identifies the derivatives of the
gain with the limits of the derivatives of the truncations:

* `gainDeriv_polar`: polarisation, `4 Q⁺_n(h,l) = Q⁺_n(h+l,h+l) - Q⁺_n(h-l,h-l)`,
  by the symmetry of the truncated gain under the exchange of the outgoing
  velocities;
* `gainDeriv_tlu`: uniform Cauchy bounds on balls give locally uniform convergence;
* `gainDeriv_deriv_tendsto`: for phase-regular `h, l` with locally bounded jets,
  the moving-frame derivatives of the truncations converge pointwise to those of
  the gain. The convergence of the truncated derivatives is the core estimate
  `gainReg_core_cauchy` (for `h ± l`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The bilinear gain `Q⁺(h,l)` smoothly truncated in the relative velocity `w - v`. -/
def gainDerivTrunc (h l : Gas) (n : ℕ) : Gas := fun t x v =>
  ∫ p, gainRegCut n (p.1 - v) * gainTerm κ (h t x) (l t x) v p ∂collisionMeasure

/-- On the diagonal the truncation is `gainRegTrunc`. -/
private theorem gainDerivTrunc_diag (g : Gas) (n : ℕ) (t : ℝ) (z : Vel × Vel) :
    gainDerivTrunc g g n t z.1 z.2 = gainRegTrunc g n t z := rfl

/-! ### Integrability -/

/-- A product of continuous slices bounded by `M W` at the outgoing velocities
is integrable against the collision measure (`gain_estimate`). -/
private theorem gainDeriv_prod_integrable {a b : Vel → ℝ} {M s : ℝ} {x : Vel} (hM : 0 ≤ M)
    (hs : s ∈ Icc (0 : ℝ) 2) (hs1 : s ≠ 1) (ha : Continuous a) (hb : Continuous b)
    (haW : ∀ u, |a u| ≤ M * W s x u) (hbW : ∀ u, |b u| ≤ M * W s x u) (v : Vel) :
    Integrable (fun p : CollisionSpace => a (postV v p.1 p.2.val) * b (postW v p.1 p.2.val))
      collisionMeasure := by
  obtain ⟨C, hC, hg⟩ := gain_estimate
  have hV : Continuous (fun p : CollisionSpace => postV v p.1 p.2.val) := by
    unfold postV; fun_prop
  have hW : Continuous (fun p : CollisionSpace => postW v p.1 p.2.val) := by
    unfold postW; fun_prop
  refine ⟨((ha.comp hV).mul (hb.comp hW)).aestronglyMeasurable, ?_⟩
  have hle : ∫⁻ p, ‖a (postV v p.1 p.2.val) * b (postW v p.1 p.2.val)‖ₑ ∂collisionMeasure ≤
      ENNReal.ofReal (M * M) * ENNReal.ofReal (C * K s ^ 2 * P v) := by
    calc ∫⁻ p, ‖a (postV v p.1 p.2.val) * b (postW v p.1 p.2.val)‖ₑ ∂collisionMeasure
        ≤ ∫⁻ p, ENNReal.ofReal (M * M) * ENNReal.ofReal
            (W s x (postV v p.1 p.2.val) * W s x (postW v p.1 p.2.val)) ∂collisionMeasure := by
          refine lintegral_mono fun p => ?_
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity), abs_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := W_pos s x (postV v p.1 p.2.val)
          calc |a (postV v p.1 p.2.val)| * |b (postW v p.1 p.2.val)|
              ≤ (M * W s x (postV v p.1 p.2.val)) * (M * W s x (postW v p.1 p.2.val)) :=
                mul_le_mul (haW _) (hbW _) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = ENNReal.ofReal (M * M) * ∫⁻ p, ENNReal.ofReal
            (W s x (postV v p.1 p.2.val) * W s x (postW v p.1 p.2.val)) ∂collisionMeasure :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl (hg s hs hs1 x v)
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- The truncated product is integrable. -/
private theorem gainDeriv_cut_integrable {a b : Vel → ℝ} {M s : ℝ} {x : Vel} (hM : 0 ≤ M)
    (hs : s ∈ Icc (0 : ℝ) 2) (hs1 : s ≠ 1) (ha : Continuous a) (hb : Continuous b)
    (haW : ∀ u, |a u| ≤ M * W s x u) (hbW : ∀ u, |b u| ≤ M * W s x u) (n : ℕ) (v : Vel) :
    Integrable (fun p : CollisionSpace =>
      gainRegCut n (p.1 - v) * (a (postV v p.1 p.2.val) * b (postW v p.1 p.2.val)))
      collisionMeasure := by
  refine (gainDeriv_prod_integrable hM hs hs1 ha hb haW hbW v).bdd_mul (c := 1)
    ((gainRegCut_continuous n).comp (continuous_fst.sub continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (gainRegCut_mem _ _).1]
  exact (gainRegCut_mem _ _).2

/-! ### Polarisation -/

/-- Exchanging the outgoing velocities leaves the truncated integral unchanged. -/
private theorem gainDeriv_swap (n : ℕ) (v : Vel) (F : Vel → Vel → ℝ) :
    (∫ p, gainRegCut n (p.1 - v) * F (postV v p.1 p.2.val) (postW v p.1 p.2.val)
      ∂collisionMeasure) =
      ∫ p, gainRegCut n (p.1 - v) * F (postW v p.1 p.2.val) (postV v p.1 p.2.val)
        ∂collisionMeasure := by
  have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
      collisionMeasure collisionMeasure :=
    (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
  rw [← hp.integral_comp (MeasurableEmbedding.id.prodMap measurableEmbedding_neg)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Prod.map, id, coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg, neg_neg]

/-- Polarisation of the truncated gain:
`4 Q⁺_n(h,l) = Q⁺_n(h+l,h+l) - Q⁺_n(h-l,h-l)` for continuous slices bounded
by `M W`. -/
theorem gainDeriv_polar {h l : Gas} {t : ℝ} {x : Vel} {M : ℝ} (hM : 0 ≤ M)
    (ht : t ∈ Icc (0 : ℝ) 2) (ht1 : t ≠ 1) (hc : Continuous (h t x)) (lc : Continuous (l t x))
    (hW : ∀ u, |h t x u| ≤ M * W t x u) (lW : ∀ u, |l t x u| ≤ M * W t x u) (n : ℕ) (v : Vel) :
    4 * gainDerivTrunc h l n t x v = gainRegTrunc (h + l) n t (x, v) - gainRegTrunc (h - l) n t (x, v) := by
  have hpW : ∀ u, |(h + l) t x u| ≤ (2 * M) * W t x u := fun u => by
    simp only [Pi.add_apply]
    have := abs_add_le (h t x u) (l t x u)
    linarith [hW u, lW u]
  have hmW : ∀ u, |(h - l) t x u| ≤ (2 * M) * W t x u := fun u => by
    simp only [Pi.sub_apply]
    have := abs_sub (h t x u) (l t x u)
    linarith [hW u, lW u]
  have hpc : Continuous ((h + l) t x) := by simpa using hc.add lc
  have hmc : Continuous ((h - l) t x) := by simpa using hc.sub lc
  have hM2 : 0 ≤ 2 * M := by positivity
  have Ip := gainDeriv_cut_integrable hM2 ht ht1 hpc hpc hpW hpW n v
  have Im := gainDeriv_cut_integrable hM2 ht ht1 hmc hmc hmW hmW n v
  have I1 := gainDeriv_cut_integrable hM ht ht1 hc lc hW lW n v
  have I2 := gainDeriv_cut_integrable hM ht ht1 lc hc lW hW n v
  unfold gainDerivTrunc gainRegTrunc
  simp only [gainTerm_kappa]
  rw [← integral_sub Ip Im]
  have e : ∀ p : CollisionSpace,
      gainRegCut n (p.1 - v) * ((h + l) t x (postV v p.1 p.2.val) * (h + l) t x (postW v p.1 p.2.val)) -
        gainRegCut n (p.1 - v) *
          ((h - l) t x (postV v p.1 p.2.val) * (h - l) t x (postW v p.1 p.2.val)) =
      2 * (gainRegCut n (p.1 - v) * (h t x (postV v p.1 p.2.val) * l t x (postW v p.1 p.2.val))) +
        2 * (gainRegCut n (p.1 - v) * (l t x (postV v p.1 p.2.val) * h t x (postW v p.1 p.2.val))) :=
    fun p => by simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [integral_congr_ae (Eventually.of_forall e), integral_add (I1.const_mul 2) (I2.const_mul 2),
    integral_const_mul, integral_const_mul]
  have hsw := gainDeriv_swap n v (fun a b => l t x a * h t x b)
  rw [hsw]
  have e2 : ∀ p : CollisionSpace,
      gainRegCut n (p.1 - v) * (l t x (postW v p.1 p.2.val) * h t x (postV v p.1 p.2.val)) =
      gainRegCut n (p.1 - v) * (h t x (postV v p.1 p.2.val) * l t x (postW v p.1 p.2.val)) :=
    fun p => by ring
  rw [integral_congr_ae (Eventually.of_forall e2)]
  ring

/-! ### Smoothness of the truncations -/

/-- The truncated gain of a phase-regular gas is `C⁸` in phase before the focus. -/
private theorem gainDeriv_gainReg_contDiff {g : Gas} (hg : PhaseRegular g) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (n : ℕ) : ContDiff ℝ 8 (gainRegTrunc g n t) := by
  set Kn : Set CollisionSpace := Metric.closedBall (0 : Vel) (2 * ((n : ℝ) + 1)) ×ˢ univ with hKn
  have hKc : IsCompact Kn := (isCompact_closedBall _ _).prod isCompact_univ
  have hKm : MeasurableSet Kn := measurableSet_closedBall.prod MeasurableSet.univ
  have hKf : collisionMeasure Kn ≠ ⊤ := by
    rw [hKn, collisionMeasure, Measure.prod_prod, smul_apply, smul_eq_mul]
    refine (ENNReal.mul_lt_top measure_closedBall_lt_top
      (ENNReal.mul_lt_top ?_ (measure_lt_top _ _))).ne
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))
  have hset : ∀ z, gainRegTrunc g n t z = ∫ ω in Kn, gainRegPhi g n t z ω ∂collisionMeasure := by
    intro z
    rw [gainRegTrunc_eq, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro ω hω
    have h2 : 2 * ((n : ℝ) + 1) ≤ ‖ω.1‖ := by
      simp only [hKn, mem_prod, Metric.mem_closedBall, dist_zero_right, mem_univ, and_true,
        not_le] at hω
      exact hω.le
    simp [gainRegPhi, gainRegCut_eq_zero h2]
  have hcomp := collReg_compact_integral (μ := collisionMeasure) (Φ := gainRegPhi g n)
    (K := Kn) (N := 8) hKc hKm hKf (fun s hs ω _ => gainReg_phi_contDiff hg hs n ω)
    (fun j hj => (gainReg_phi_continuousOn hg hj n).mono
      (prod_mono subset_rfl (prod_mono subset_rfl (subset_univ _))))
  have e : gainRegTrunc g n t = fun z => ∫ ω in Kn, gainRegPhi g n t z ω ∂collisionMeasure :=
    funext hset
  rw [e]
  exact hcomp.1.1 t ht

/-! ### Cauchy sequences of functions -/

/-- Uniform Cauchy bounds on every ball give locally uniform convergence to the
pointwise limit. -/
theorem gainDeriv_tlu {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] [CompleteSpace F] (s : ℕ → E → F)
    (hs : ∀ r : ℝ, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ n m : ℕ, n ≤ m → ∀ z : E, ‖z‖ ≤ r → ‖s m z - s n z‖ ≤ b n) :
    TendstoLocallyUniformly s (fun z => limUnder atTop (fun n => s n z)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨b, hb, hbs⟩ := hs r
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hb.eventually (gt_mem_nhds hε))
  filter_upwards [eventually_ge_atTop n₀] with n hn z hz
  have hz' : ‖z‖ ≤ r := by simpa using hr hz
  have hdist : ∀ a c : ℕ, a ≤ c → dist (s a z) (s c z) ≤ b a := fun a c hac => by
    rw [dist_eq_norm, norm_sub_rev]; exact hbs a c hac z hz'
  have hcs : CauchySeq (fun m => s m z) := cauchySeq_of_le_tendsto_0' _ hdist hb
  have hconv := hcs.tendsto_limUnder
  have hlim : Tendsto (fun m => dist (s m z) (s n z)) atTop
      (𝓝 (dist (limUnder atTop (fun m => s m z)) (s n z))) :=
    hconv.dist tendsto_const_nhds
  have hle : dist (limUnder atTop (fun m => s m z)) (s n z) ≤ b n :=
    le_of_tendsto hlim (eventually_atTop.mpr ⟨n, fun m hm => by
      rw [dist_comm]; exact hdist n m hm⟩)
  exact hle.trans_lt (hn₀ n hn)

/-! ### Pointwise convergence of the truncations -/

/-- `|g| ≤ N_8(g) W` for a finite jet norm. -/
private theorem gainDeriv_abs_le {g : Gas} {t : ℝ} (hfin : jetNorm g t ≠ ⊤) (x u : Vel) :
    |g t x u| ≤ (jetNorm g t).toReal * W t x u := by
  have hfin0 : volterraNorm 0 g t ≠ ⊤ := ne_top_of_le_ne_top hfin (volterra_norm_le_jetNorm 0 g t)
  have h1 := bilinEst_volterra_term_le (j := 0) (k := 0) le_rfl (by norm_num) hfin0 (x + τ t • u, u)
  rw [jetEst_volterra_term_zero] at h1
  simp only [add_sub_cancel_right] at h1
  rw [div_le_iff₀ (Wstar_pos _ _ _)] at h1
  refine h1.trans ?_
  calc (volterraNorm 0 g t).toReal * Wstar t x u ≤ (jetNorm g t).toReal * Wstar t x u :=
        mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hfin (volterra_norm_le_jetNorm 0 g t))
          (Wstar_pos _ _ _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (collReg_Wstar_le_W _ _ _) ENNReal.toReal_nonneg

/-- The truncations converge pointwise to the gain (dominated convergence). -/
private theorem gainDeriv_trunc_tendsto {h l : Gas} {t : ℝ} {x v : Vel}
    (hint : Integrable (gainTerm κ (h t x) (l t x) v) collisionMeasure) :
    Tendsto (fun n => gainDerivTrunc h l n t x v) atTop (𝓝 (gain κ h l t x v)) := by
  unfold gainDerivTrunc gain
  refine tendsto_integral_of_dominated_convergence
    (fun p => ‖gainTerm κ (h t x) (l t x) v p‖) (fun n => ?_) hint.norm
    (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
  · exact (((gainRegCut_continuous n).comp (continuous_fst.sub continuous_const)).aestronglyMeasurable).mul
      hint.aestronglyMeasurable
  · rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (gainRegCut_mem _ _).1]
    exact (gainRegCut_mem _ _).2
  · refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop ⌈‖p.1 - v‖⌉₊] with n hn
    have h1 := Nat.le_ceil ‖p.1 - v‖
    have h2 : (⌈‖p.1 - v‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    rw [gainRegCut_eq_one (by linarith), one_mul]

/-! ### Sums and differences -/

/-- The jet norm of a sum. -/
private theorem gainDeriv_jet_add {h l : Gas} (hh : PhaseRegular h) (hl : PhaseRegular l) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : jetNorm (h + l) t ≤ jetNorm h t + jetNorm l t := by
  rw [← volterra_norm_eight, ← volterra_norm_eight, ← volterra_norm_eight]
  exact volterra_norm_add_le (fun _ => rfl) (volterra_movingFrame_contDiff hh ht)
    (volterra_movingFrame_contDiff hl ht)

/-- The jet norm of a difference. -/
private theorem gainDeriv_jet_sub {h l : Gas} (hh : PhaseRegular h) (hl : PhaseRegular l) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : jetNorm (h - l) t ≤ jetNorm h t + jetNorm l t := by
  rw [← volterra_norm_eight, ← volterra_norm_eight, ← volterra_norm_eight]
  have hc : ContDiff ℝ 8 (movingFrame (-l) t) := (volterra_movingFrame_contDiff hl ht).neg
  calc volterraNorm 8 (h - l) t ≤ volterraNorm 8 h t + volterraNorm 8 (-l) t :=
        volterra_norm_add_le (h₁ := h) (h₂ := -l) (fun w => by simp [movingFrame, sub_eq_add_neg])
          (volterra_movingFrame_contDiff hh ht) hc
    _ = _ := by rw [bilinEst_volterra_norm_neg]

/-- A sum of phase-regular gases is phase regular. -/
private theorem gainDeriv_pr_add {h l : Gas} (hh : PhaseRegular h) (hl : PhaseRegular l) :
    PhaseRegular (h + l) :=
  (FamilyRegular.add hh hl).congr fun _ _ => rfl

/-- A difference of phase-regular gases is phase regular. -/
private theorem gainDeriv_pr_sub {h l : Gas} (hh : PhaseRegular h) (hl : PhaseRegular l) :
    PhaseRegular (h - l) :=
  (collReg_family_sub hh hl).congr fun _ _ => rfl

/-! ### The derivatives of the gain as limits -/

/-- For phase-regular `h, l` with locally bounded jets, the gain slice is `C⁸`
and the moving-frame derivatives of the truncations converge to those of the
gain `Q⁺(h,l)`. The convergence is `gainReg_core_cauchy` applied to `h ± l`, after
polarisation (`gainDeriv_polar`). -/
theorem gainDeriv_deriv_tendsto {h l : Gas} (hh : PhaseRegular h) (hl : PhaseRegular l)
    (jh : ∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm h t ≤ ENNReal.ofReal M)
    (jl : ∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm l t ≤ ENNReal.ofReal M)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {j : ℕ} (hj : j ≤ 8) (w : Vel × Vel) :
    Tendsto (fun n => iteratedFDeriv ℝ j (movingFrame (gainDerivTrunc h l n) t) w) atTop
      (𝓝 (iteratedFDeriv ℝ j (movingFrame (gain κ h l) t) w)) := by
  obtain ⟨Mh, hMh⟩ := jh t ht.2
  obtain ⟨Ml, hMl⟩ := jl t ht.2
  set M := max Mh 0 + max Ml 0 with hMdef
  have hM : 0 ≤ M := by positivity
  have hsI : ∀ s ∈ Icc 0 t, s ∈ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hht : ∀ s ∈ Icc 0 t, jetNorm h s ≤ ENNReal.ofReal (max Mh 0) := fun s hs =>
    (hMh s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hlt : ∀ s ∈ Icc 0 t, jetNorm l s ≤ ENNReal.ofReal (max Ml 0) := fun s hs =>
    (hMl s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hsum : ∀ s ∈ Icc 0 t, jetNorm h s + jetNorm l s ≤ ENNReal.ofReal M := fun s hs => by
    rw [hMdef, ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    exact add_le_add (hht s hs) (hlt s hs)
  have hpM : ∀ s ∈ Icc 0 t, jetNorm (h + l) s ≤ ENNReal.ofReal M := fun s hs =>
    (gainDeriv_jet_add hh hl (hsI s hs)).trans (hsum s hs)
  have hmM : ∀ s ∈ Icc 0 t, jetNorm (h - l) s ≤ ENNReal.ofReal M := fun s hs =>
    (gainDeriv_jet_sub hh hl (hsI s hs)).trans (hsum s hs)
  have hpr := gainDeriv_pr_add hh hl
  have hmr := gainDeriv_pr_sub hh hl
  -- the slices at time `t`
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
  have ht1 : t ≠ 1 := ht.2.ne
  have htt : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
  have hfinh : jetNorm h t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hht t htt)
  have hfinl : jetNorm l t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlt t htt)
  set Mt := (jetNorm h t).toReal + (jetNorm l t).toReal
  have hMt : 0 ≤ Mt := by positivity
  have hW : ∀ x u, |h t x u| ≤ Mt * W t x u := fun x u =>
    (gainDeriv_abs_le hfinh x u).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right ENNReal.toReal_nonneg) (W_pos _ _ _).le)
  have lW : ∀ x u, |l t x u| ≤ Mt * W t x u := fun x u =>
    (gainDeriv_abs_le hfinl x u).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left ENNReal.toReal_nonneg) (W_pos _ _ _).le)
  have hcont : ∀ x, Continuous (h t x) := fun x =>
    (hh.1 t ht).continuous.comp (continuous_const.prodMk continuous_id)
  have lcont : ∀ x, Continuous (l t x) := fun x =>
    (hl.1 t ht).continuous.comp (continuous_const.prodMk continuous_id)
  -- the truncations in `(x, v)`
  set φ : ℕ → Vel × Vel → ℝ := fun n z => gainDerivTrunc h l n t z.1 z.2 with hφ
  have hφe : ∀ n, φ n = (1 / 4 : ℝ) • (gainRegTrunc (h + l) n t - gainRegTrunc (h - l) n t) := by
    intro n
    funext z
    have := gainDeriv_polar hMt ht2 ht1 (hcont z.1) (lcont z.1) (hW z.1) (lW z.1) n z.2
    simp only [hφ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Prod.mk.eta] at this ⊢
    rw [← this]
    ring
  have hcp := fun n => gainDeriv_gainReg_contDiff hpr ht n
  have hcm := fun n => gainDeriv_gainReg_contDiff hmr ht n
  have hd : ∀ n, ContDiff ℝ 8 (gainRegTrunc (h + l) n t - gainRegTrunc (h - l) n t) :=
    fun n => (hcp n).sub (hcm n)
  have hφc : ∀ n, ContDiff ℝ 8 (φ n) := fun n => by
    rw [hφe n]; exact (hd n).const_smul (1 / 4 : ℝ)
  have hDφ : ∀ n, ∀ m ≤ 8, ∀ z, iteratedFDeriv ℝ m (φ n) z =
      (1 / 4 : ℝ) • (iteratedFDeriv ℝ m (gainRegTrunc (h + l) n t) z -
        iteratedFDeriv ℝ m (gainRegTrunc (h - l) n t) z) := by
    intro n m hm z
    have hm' : ((m : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hm
    rw [hφe n, iteratedFDeriv_const_smul_apply ((hd n).contDiffAt.of_le hm'),
      iteratedFDeriv_sub_apply ((hcp n).contDiffAt.of_le hm') ((hcm n).contDiffAt.of_le hm')]
  -- uniform Cauchy bounds on balls
  have hcauchy : ∀ m ≤ 8, ∀ r : ℝ, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ n n' : ℕ, n ≤ n' → ∀ z : Vel × Vel, ‖z‖ ≤ r →
        ‖iteratedFDeriv ℝ m (φ n') z - iteratedFDeriv ℝ m (φ n) z‖ ≤ b n := by
    intro m hm r
    obtain ⟨C, ℓ, hC, hℓ, hcore⟩ := gainReg_core_cauchy t ht.2 r
    refine ⟨fun n => (1 / 4 : ℝ) * (C * M ^ 2 * ℓ n + C * M ^ 2 * ℓ n), ?_, ?_⟩
    · have := ((hℓ.const_mul (C * M ^ 2)).add (hℓ.const_mul (C * M ^ 2))).const_mul (1 / 4 : ℝ)
      simpa using this
    · intro n n' hnn' z hz
      have h1 := hcore (h + l) hpr M hM hpM n n' hnn' t htt z hz m hm
      have h2 := hcore (h - l) hmr M hM hmM n n' hnn' t htt z hz m hm
      rw [hDφ n' m hm z, hDφ n m hm z, ← smul_sub, norm_smul]
      set A' := iteratedFDeriv ℝ m (gainRegTrunc (h + l) n' t) z
      set A := iteratedFDeriv ℝ m (gainRegTrunc (h + l) n t) z
      set B' := iteratedFDeriv ℝ m (gainRegTrunc (h - l) n' t) z
      set B := iteratedFDeriv ℝ m (gainRegTrunc (h - l) n t) z
      have e : A' - B' - (A - B) = (A' - A) - (B' - B) := by abel
      rw [e, Real.norm_of_nonneg (by norm_num)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by norm_num)
  have htlu : ∀ m ≤ 8, TendstoLocallyUniformly (fun n z => iteratedFDeriv ℝ m (φ n) z)
      (fun z => limUnder atTop (fun n => iteratedFDeriv ℝ m (φ n) z)) atTop :=
    fun m hm => gainDeriv_tlu _ (hcauchy m hm)
  -- pointwise convergence to the gain
  have hlim : ∀ z : Vel × Vel, Tendsto (fun n => φ n z) atTop (𝓝 (gain κ h l t z.1 z.2)) := by
    intro z
    have e : gainTerm κ (h t z.1) (l t z.1) z.2 =
        fun p => h t z.1 (postV z.2 p.1 p.2.val) * l t z.1 (postW z.2 p.1 p.2.val) :=
      funext fun p => gainTerm_kappa _ _ _ _
    have hint : Integrable (gainTerm κ (h t z.1) (l t z.1) z.2) collisionMeasure := by
      rw [e]
      exact gainDeriv_prod_integrable hMt ht2 ht1 (hcont z.1) (lcont z.1) (hW z.1) (lW z.1) z.2
    exact gainDeriv_trunc_tendsto hint
  set G : Vel × Vel → FormalMultilinearSeries ℝ (Vel × Vel) ℝ :=
    fun z m => limUnder atTop (fun n => iteratedFDeriv ℝ m (φ n) z) with hG
  obtain ⟨hgc, hgD⟩ := contDiff_of_tendstoLocallyUniformly_iteratedFDeriv (N := 8) (f := φ)
    (g := fun z => gain κ h l t z.1 z.2) (G := G) hφc (fun m hm => htlu m hm) hlim
  have hpt : ∀ z, Tendsto (fun n => iteratedFDeriv ℝ j (φ n) z) atTop
      (𝓝 (iteratedFDeriv ℝ j (fun z : Vel × Vel => gain κ h l t z.1 z.2) z)) := fun z => by
    rw [hgD j hj z]
    exact (tendstoLocallyUniformlyOn_univ.mpr (htlu j hj)).tendsto_at (mem_univ z)
  -- the moving frame
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
  have e1 : ∀ n, iteratedFDeriv ℝ j (movingFrame (gainDerivTrunc h l n) t) w =
      (iteratedFDeriv ℝ j (φ n) (bilinEstBack t w)).compContinuousLinearMap
        (fun _ => bilinEstBack t) := fun n =>
    (bilinEstBack t).iteratedFDeriv_comp_right (hφc n) w hj'
  have e2 : iteratedFDeriv ℝ j (movingFrame (gain κ h l) t) w =
      (iteratedFDeriv ℝ j (fun z : Vel × Vel => gain κ h l t z.1 z.2) (bilinEstBack t w)).compContinuousLinearMap
        (fun _ => bilinEstBack t) :=
    (bilinEstBack t).iteratedFDeriv_comp_right hgc w hj'
  simp only [e1, e2]
  have hc := ((ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin j => bilinEstBack t)).continuous.tendsto _).comp (hpt (bilinEstBack t w))
  simpa [Function.comp_def, ContinuousMultilinearMap.compContinuousLinearMapL_apply] using hc

end BoltzmannBlowup.Torus
