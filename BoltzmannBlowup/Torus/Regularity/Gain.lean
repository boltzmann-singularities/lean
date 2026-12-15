module

public import BoltzmannBlowup.Torus.Regularity.Input
public import BoltzmannBlowup.Torus.Regularity.DistantGain
public import BoltzmannBlowup.Torus.Regularity.Family
public import BoltzmannBlowup.Torus.Regularity.Density
public import BoltzmannBlowup.Torus.Construction.GainBound

/-!
# Regularity of the gain (§3.2)

The analytic input of §3.2 (`eq:dergain`), in qualitative form.

The gain is truncated smoothly in the relative velocity (`gainRegTrunc`,
`Torus/Regularity/DistantGain.lean`). After the change of variables `w = v + q`
the truncated gain is an integral over a compact set of `q` and angles of
`χ_n(q) g(x, v + q⁺) g(x, v + q⁻)`, hence phase regular
(`collReg_compact_integral`). The derivatives of the truncations are uniformly
Cauchy on `[0,S] × B_r` by the core estimate `gainReg_core_cauchy`, and the
truncations converge pointwise to the gain by dominated convergence (the gain
of `W` is finite, `gain_estimate`). `collReg_limit_regular` concludes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

/-! ### Relative variables -/

/-- The outgoing velocity in relative variables. -/
theorem gainReg_postV_shift (v q σ : Vel) : postV v (v + q) σ = v + postV 0 q σ := by
  have h1 : ‖v - (v + q)‖ = ‖q‖ := by rw [sub_add_cancel_left, norm_neg]
  have h2 : ‖(0 : Vel) - q‖ = ‖q‖ := by rw [zero_sub, norm_neg]
  simp only [postV, h1, h2]
  module

/-- The outgoing partner velocity in relative variables. -/
theorem gainReg_postW_shift (v q σ : Vel) : postW v (v + q) σ = v + postW 0 q σ := by
  have h1 : ‖v - (v + q)‖ = ‖q‖ := by rw [sub_add_cancel_left, norm_neg]
  have h2 : ‖(0 : Vel) - q‖ = ‖q‖ := by rw [zero_sub, norm_neg]
  simp only [postW, h1, h2]
  module

/-- The collision measure is invariant under translation of the partner velocity. -/
theorem gainReg_integral_shift (v : Vel) (F : CollisionSpace → ℝ) :
    ∫ p, F p ∂collisionMeasure = ∫ p, F (v + p.1, p.2) ∂collisionMeasure := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.addLeft v)
        (MeasurableEquiv.refl (Metric.sphere (0 : Vel) 1))) collisionMeasure collisionMeasure := by
    unfold collisionMeasure
    exact (measurePreserving_add_left volume v).prod (MeasurePreserving.id _)
  exact (hmp.integral_comp' F).symm

/-! ### The pair of post-collisional values -/

private theorem gainReg_family_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ} {G : ℝ → E → ℝ} (hG : FamilyRegular N G)
    (L : F →L[ℝ] E) : FamilyRegular N (fun t w => G t (L w)) := by
  refine ⟨fun t ht => (hG.1 t ht).comp L.contDiff, fun j hj => ?_⟩
  have hrep : ∀ p : ℝ × F, p ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set F) →
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => L)
          (iteratedFDeriv ℝ j (G p.1) (L p.2)) =
        iteratedFDeriv ℝ j (fun w => G p.1 (L w)) p.2 := by
    intro p hp
    exact (L.iteratedFDeriv_comp_right (hG.1 p.1 hp.1) p.2 (by exact_mod_cast hj)).symm
  refine ContinuousOn.congr ?_ (fun p hp => (hrep p hp).symm)
  have h1 : ContinuousOn (fun p : ℝ × F => iteratedFDeriv ℝ j (G p.1) (L p.2))
      (Ico 0 1 ×ˢ univ) :=
    (hG.2 j hj).comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)).continuousOn
      fun p hp => ⟨hp.1, mem_univ _⟩
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin j => L)).continuous.comp_continuousOn h1

/-- The product of the values of `g` at the offsets `p.2 = (a, b)` from the
phase point `p.1 = (x, v)`. -/
def gainRegPair (g : Gas) (t : ℝ) (p : (Vel × Vel) × (Vel × Vel)) : ℝ :=
  g t p.1.1 (p.1.2 + p.2.1) * g t p.1.1 (p.1.2 + p.2.2)

private def gainRegL₁ : ((Vel × Vel) × (Vel × Vel)) →L[ℝ] (Vel × Vel) :=
  ((ContinuousLinearMap.fst ℝ Vel Vel).comp (ContinuousLinearMap.fst ℝ (Vel × Vel) (Vel × Vel))).prod
    ((ContinuousLinearMap.snd ℝ Vel Vel).comp (ContinuousLinearMap.fst ℝ (Vel × Vel) (Vel × Vel)) +
      (ContinuousLinearMap.fst ℝ Vel Vel).comp (ContinuousLinearMap.snd ℝ (Vel × Vel) (Vel × Vel)))

private def gainRegL₂ : ((Vel × Vel) × (Vel × Vel)) →L[ℝ] (Vel × Vel) :=
  ((ContinuousLinearMap.fst ℝ Vel Vel).comp (ContinuousLinearMap.fst ℝ (Vel × Vel) (Vel × Vel))).prod
    ((ContinuousLinearMap.snd ℝ Vel Vel).comp (ContinuousLinearMap.fst ℝ (Vel × Vel) (Vel × Vel)) +
      (ContinuousLinearMap.snd ℝ Vel Vel).comp (ContinuousLinearMap.snd ℝ (Vel × Vel) (Vel × Vel)))

/-- The pair of values of a phase-regular gas is a phase-regular family. -/
private theorem gainReg_pair_regular {g : Gas} (hg : PhaseRegular g) : FamilyRegular 8 (gainRegPair g) := by
  refine (collReg_family_mul (gainReg_family_comp hg gainRegL₁) (gainReg_family_comp hg gainRegL₂)).congr
    fun t _ => funext fun p => ?_
  simp [gainRegPair, gainRegL₁, gainRegL₂]

/-! ### The truncated integrand -/

/-- The offsets `(q⁺, q⁻)` of the post-collisional velocities from `v`. -/
def gainRegOff (ω : CollisionSpace) : Vel × Vel := (postV 0 ω.1 ω.2.val, postW 0 ω.1 ω.2.val)

private theorem gainRegOff_continuous : Continuous gainRegOff := by
  unfold gainRegOff postV postW; fun_prop

/-- The truncated gain integrand in relative variables. -/
def gainRegPhi (g : Gas) (n : ℕ) (t : ℝ) (z : Vel × Vel) (ω : CollisionSpace) : ℝ :=
  gainRegCut n ω.1 * gainRegPair g t (z, gainRegOff ω)

/-- The truncated gain in relative variables. -/
theorem gainRegTrunc_eq (g : Gas) (n : ℕ) (t : ℝ) (z : Vel × Vel) :
    gainRegTrunc g n t z = ∫ ω, gainRegPhi g n t z ω ∂collisionMeasure := by
  unfold gainRegTrunc
  rw [gainReg_integral_shift z.2]
  congr 1
  funext p
  simp only [gainTerm_kappa, gainRegPhi, gainRegPair, gainRegOff, gainReg_postV_shift, gainReg_postW_shift,
    add_sub_cancel_left]

/-- The inclusion of the phase point `z ↦ (z, 0)`. -/
def gainRegι : (Vel × Vel) →L[ℝ] (Vel × Vel) × (Vel × Vel) :=
  ContinuousLinearMap.inl ℝ (Vel × Vel) (Vel × Vel)

private theorem gainRegPhi_eq_comp (g : Gas) (n : ℕ) (t : ℝ) (ω : CollisionSpace) :
    (fun z => gainRegPhi g n t z ω) = fun z => gainRegCut n ω.1 •
      ((fun y => gainRegPair g t (y + ((0 : Vel × Vel), gainRegOff ω))) ∘ gainRegι) z := by
  funext z
  simp [gainRegPhi, gainRegι, smul_eq_mul]

/-- The integrand is smooth in phase. -/
theorem gainReg_phi_contDiff {g : Gas} (hg : PhaseRegular g) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (n : ℕ) (ω : CollisionSpace) :
    ContDiff ℝ ((8 : ℕ) : WithTop ℕ∞) (fun z => gainRegPhi g n t z ω) := by
  rw [gainRegPhi_eq_comp]
  exact (contDiff_const (c := gainRegCut n ω.1)).smul ((((gainReg_pair_regular hg).1 t ht).comp
    (contDiff_id.add contDiff_const)).comp gainRegι.contDiff)

/-- The phase derivatives of the integrand. -/
private theorem gainReg_phi_iteratedFDeriv {g : Gas} (hg : PhaseRegular g) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) {j : ℕ} (hj : j ≤ 8) (n : ℕ) (z : Vel × Vel) (ω : CollisionSpace) :
    iteratedFDeriv ℝ j (fun z => gainRegPhi g n t z ω) z =
      gainRegCut n ω.1 • ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => gainRegι)
        (iteratedFDeriv ℝ j (gainRegPair g t) (z, gainRegOff ω)) := by
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (8 : ℕ) := by exact_mod_cast hj
  have hc : ContDiff ℝ (8 : ℕ) (fun y => gainRegPair g t (y + ((0 : Vel × Vel), gainRegOff ω))) :=
    ((gainReg_pair_regular hg).1 t ht).comp (contDiff_id.add contDiff_const)
  rw [gainRegPhi_eq_comp, iteratedFDeriv_const_smul_apply'
    ((hc.comp gainRegι.contDiff).contDiffAt.of_le hj'), gainRegι.iteratedFDeriv_comp_right hc z hj',
    iteratedFDeriv_comp_add_right]
  simp [gainRegι]

/-- The phase derivatives of the integrand are jointly continuous. -/
theorem gainReg_phi_continuousOn {g : Gas} (hg : PhaseRegular g) {j : ℕ} (hj : j ≤ 8) (n : ℕ) :
    ContinuousOn (fun q : ℝ × (Vel × Vel) × CollisionSpace =>
      iteratedFDeriv ℝ j (fun z => gainRegPhi g n q.1 z q.2.2) q.2.1)
      (Ico 0 1 ×ˢ univ ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : ℝ × (Vel × Vel) × CollisionSpace =>
      iteratedFDeriv ℝ j (gainRegPair g q.1) (q.2.1, gainRegOff q.2.2)) (Ico 0 1 ×ˢ univ ×ˢ univ) :=
    ((gainReg_pair_regular hg).2 j hj).comp (f := fun q : ℝ × (Vel × Vel) × CollisionSpace =>
      (q.1, (q.2.1, gainRegOff q.2.2)))
      (continuous_fst.prodMk (continuous_snd.fst.prodMk
        (gainRegOff_continuous.comp continuous_snd.snd))).continuousOn
      fun q hq => ⟨hq.1, mem_univ _⟩
  have h2 : Continuous (fun q : ℝ × (Vel × Vel) × CollisionSpace => gainRegCut n q.2.2.1) :=
    (gainRegCut_continuous n).comp (by fun_prop)
  refine (h2.continuousOn.smul ((ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin j => gainRegι)).continuous.comp_continuousOn h1)).congr fun q hq => ?_
  exact gainReg_phi_iteratedFDeriv hg hq.1 hj n q.2.1 q.2.2

/-! ### Integrability of the gain -/

private theorem gainReg_abs_le {g : Gas} {t : ℝ} (hfin : jetNorm g t ≠ ⊤) (x v : Vel) :
    |g t x v| ≤ (jetNorm g t).toReal * W t x v := by
  set w : Vel × Vel := (x + τ t • v, v) with hw
  have hle : ENNReal.ofReal (‖(iteratedFDeriv ℝ 0 (movingFrame g t) w).compContinuousLinearMap
      (fun _ => frameScale (D w.2)⁻¹)‖ / Wstar t (w.1 - τ t • w.2) w.2) ≤ jetNorm g t :=
    le_iSup₂_of_le (f := fun (j : Fin 9) (w : Vel × Vel) => ENNReal.ofReal
      (‖(iteratedFDeriv ℝ j (movingFrame g t) w).compContinuousLinearMap
        (fun _ => frameScale (D w.2)⁻¹)‖ / Wstar t (w.1 - τ t • w.2) w.2))
      (⟨0, by norm_num⟩ : Fin 9) w le_rfl
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  have hw1 : w.1 - τ t • w.2 = x := by simp [hw]
  rw [hw1, div_le_iff₀ (Wstar_pos _ _ _)] at h2
  have h3 := ((iteratedFDeriv ℝ 0 (movingFrame g t) w).compContinuousLinearMap
      (fun _ => frameScale (D w.2)⁻¹)).le_opNorm (fun i : Fin 0 => i.elim0)
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_zero_apply,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h3
  have hmv : movingFrame g t w = g t x v := by simp [movingFrame, hw]
  rw [hmv, Real.norm_eq_abs] at h3
  exact h3.trans (h2.trans (mul_le_mul_of_nonneg_left (collReg_Wstar_le_W _ _ _)
    ENNReal.toReal_nonneg))

private theorem gainReg_gain_integrable {g : Gas} (hg : PhaseRegular g) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (hfin : jetNorm g t ≠ ⊤) (x v : Vel) :
    Integrable (gainTerm κ (g t x) (g t x) v) collisionMeasure := by
  obtain ⟨Cg, -, hgain⟩ := gain_estimate
  have hcont : Continuous (fun u => g t x u) :=
    ((hg.1 t ht).continuous).comp (by fun_prop : Continuous fun u : Vel => (x, u))
  have e : gainTerm κ (g t x) (g t x) v =
      fun p => g t x (postV v p.1 p.2.val) * g t x (postW v p.1 p.2.val) :=
    funext fun p => gainTerm_kappa _ _ _ _
  have hmeas : Continuous (gainTerm κ (g t x) (g t x) v) := by
    rw [e]
    exact (hcont.comp (by unfold postV; fun_prop)).mul (hcont.comp (by unfold postW; fun_prop))
  set J := (jetNorm g t).toReal
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  change ∫⁻ p, ‖gainTerm κ (g t x) (g t x) v p‖ₑ ∂collisionMeasure < ⊤
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := J * J))
    ((hgain t ⟨ht.1, by linarith [ht.2]⟩ ht.2.ne x v).trans_lt ENNReal.ofReal_lt_top))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (mul_nonneg hJ hJ), gainTerm_kappa, abs_mul]
  have h₁ := gainReg_abs_le hfin x (postV v p.1 p.2.val)
  have h₂ := gainReg_abs_le hfin x (postW v p.1 p.2.val)
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul h₁ h₂ (abs_nonneg _)
    (mul_nonneg hJ (W_pos _ _ _).le)).trans_eq (by ring))

/-! ### The gain -/

/-- (3.2), qualitatively. If `g` is phase regular before the focus and its
weighted jet norm `N_8` is bounded on every `[0,S]`, `S < 1`, then the gain
`Q⁺(g,g)` is phase regular.
The truncations `gainRegTrunc g n` are phase regular (`collReg_compact_integral`
in relative variables), their derivatives are uniformly Cauchy on
`[0,S] × B_r` by the core estimate `gainReg_core_cauchy` (§3.2: Carleman's
representation with the faster outgoing velocity fixed, and the plane
estimates for `W_*`), and they converge pointwise to the gain by dominated
convergence. -/
theorem collReg_gain_regular {g : Gas} (hg : PhaseRegular g)
    (hjet : ∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M) :
    PhaseRegular (fun t x v => gain κ g g t x v) := by
  have hfin : ∀ t ∈ Ico (0 : ℝ) 1, jetNorm g t ≠ ⊤ := fun t ht => by
    obtain ⟨M, hM⟩ := hjet t ht.2
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM t ⟨ht.1, le_rfl⟩)
  set Kn : ℕ → Set CollisionSpace :=
    fun n => Metric.closedBall (0 : Vel) (2 * ((n : ℝ) + 1)) ×ˢ univ with hKn
  have hKc : ∀ n, IsCompact (Kn n) := fun n => (isCompact_closedBall _ _).prod isCompact_univ
  have hKm : ∀ n, MeasurableSet (Kn n) := fun n => measurableSet_closedBall.prod MeasurableSet.univ
  have hKf : ∀ n, collisionMeasure (Kn n) ≠ ⊤ := by
    intro n
    rw [hKn, collisionMeasure, Measure.prod_prod, smul_apply, smul_eq_mul]
    refine (ENNReal.mul_lt_top measure_closedBall_lt_top
      (ENNReal.mul_lt_top ?_ (measure_lt_top _ _))).ne
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))
  have hset : ∀ n t z, gainRegTrunc g n t z = ∫ ω in Kn n, gainRegPhi g n t z ω ∂collisionMeasure := by
    intro n t z
    rw [gainRegTrunc_eq, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro ω hω
    have h2 : 2 * ((n : ℝ) + 1) ≤ ‖ω.1‖ := by
      simp only [hKn, mem_prod, Metric.mem_closedBall, dist_zero_right, mem_univ, and_true,
        not_le] at hω
      exact hω.le
    simp [gainRegPhi, gainRegCut_eq_zero h2]
  have hcomp := fun n : ℕ => collReg_compact_integral (μ := collisionMeasure) (Φ := gainRegPhi g n)
    (K := Kn n) (N := 8) (hKc n) (hKm n) (hKf n) (fun s hs ω _ => gainReg_phi_contDiff hg hs n ω)
    (fun j hj => (gainReg_phi_continuousOn hg hj n).mono
      (prod_mono subset_rfl (prod_mono subset_rfl (subset_univ _))))
  have hF : ∀ n, FamilyRegular 8 (fun t z => gainRegTrunc g n t z) := fun n =>
    (hcomp n).1.congr fun t _ => funext fun z => (hset n t z).symm
  let G : ℝ → Vel × Vel → FormalMultilinearSeries ℝ (Vel × Vel) ℝ := fun t z j =>
    limUnder atTop (fun m => iteratedFDeriv ℝ j (gainRegTrunc g m t) z)
  refine (collReg_limit_regular (E := Vel × Vel) (N := 8) (fun n t z => gainRegTrunc g n t z)
    (fun t z => gain κ g g t z.1 z.2) G hF ?_ ?_).1
  · intro S hS r j hj ε hε
    obtain ⟨C, ℓ, -, hℓ, hcore⟩ := gainReg_core_cauchy S hS r
    obtain ⟨M, hM⟩ := hjet S hS
    set M' := max M 0
    have hM' : ∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M' := fun t ht =>
      (hM t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hb := hcore g hg M' (le_max_right _ _) hM'
    have hlim0 : Tendsto (fun n => C * M' ^ 2 * ℓ n) atTop (𝓝 0) := by
      simpa using hℓ.const_mul (C * M' ^ 2)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hlim0.eventually (ge_mem_nhds hε))
    refine ⟨n₀, fun n hn t ht z hz => ?_⟩
    set s : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin j => Vel × Vel) ℝ :=
      fun m => iteratedFDeriv ℝ j (gainRegTrunc g m t) z with hs
    have hdist : ∀ a b : ℕ, a ≤ b → ‖s a - s b‖ ≤ C * M' ^ 2 * ℓ a := fun a b hab => by
      rw [norm_sub_rev]; exact hb a b hab t ht z hz j hj
    have hcs : CauchySeq s :=
      cauchySeq_of_le_tendsto_0' _ (fun a b hab => by rw [dist_eq_norm]; exact hdist a b hab)
        hlim0
    have hconv : Tendsto s atTop (𝓝 (G t z j)) := hcs.tendsto_limUnder
    have hlimn : Tendsto (fun m => ‖s n - s m‖) atTop (𝓝 ‖s n - G t z j‖) :=
      (tendsto_const_nhds.sub hconv).norm
    have hle : ‖s n - G t z j‖ ≤ C * M' ^ 2 * ℓ n :=
      le_of_tendsto hlimn (eventually_atTop.mpr ⟨n, fun m hm => hdist n m hm⟩)
    exact hle.trans (hn₀ n hn)
  · intro t ht z
    have hint := gainReg_gain_integrable hg ht (hfin t ht) z.1 z.2
    show Tendsto (fun n => gainRegTrunc g n t z) atTop (𝓝 (gain κ g g t z.1 z.2))
    unfold gainRegTrunc gain
    refine tendsto_integral_of_dominated_convergence
      (fun p => ‖gainTerm κ (g t z.1) (g t z.1) z.2 p‖) (fun n => ?_) hint.norm
      (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · exact (((gainRegCut_continuous n).comp (continuous_fst.sub continuous_const)).aestronglyMeasurable).mul
        hint.aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (gainRegCut_mem _ _).1]
      exact (gainRegCut_mem _ _).2
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop ⌈‖p.1 - z.2‖⌉₊] with n hn
      have h1 := Nat.le_ceil ‖p.1 - z.2‖
      have h2 : (⌈‖p.1 - z.2‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      rw [gainRegCut_eq_one (by linarith), one_mul]

end BoltzmannBlowup.Torus
