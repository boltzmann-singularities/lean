module

public import BoltzmannBlowup.Torus.Regularity.CarlemanDifference

/-!
# Smoothness of parametric integrals and the truncated gain (§3.2, `eq:dergain`)

* `carleman_contDiffOn_integral`: a dominated family of `C^N` integrands has a
  `C^N` integral on an open set.
* `carlemanTrunc_contDiff`, `carlemanTrunc_bound`: each truncation `carlemanTrunc g k t`
  is `C^8` in the phase point, with derivatives `≤ C_k M²` on bounded sets.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

section Integral

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω] {μ : Measure Ω}

/-- A dominated family of `C^N` integrands has a `C^N` integral. -/
theorem carleman_contDiffOn_integral {N : ℕ} {Φ : E → Ω → F} {U : Set E} (hU : IsOpen U)
    (hs : ∀ ω, ContDiffOn ℝ N (fun z => Φ z ω) U)
    (hm : ∀ j ≤ N, ∀ z ∈ U, AEStronglyMeasurable
      (fun ω => iteratedFDeriv ℝ j (fun z => Φ z ω) z) μ)
    {b : Ω → ℝ} (hb : Integrable b μ)
    (hbd : ∀ j ≤ N, ∀ z ∈ U, ∀ ω, ‖iteratedFDeriv ℝ j (fun z => Φ z ω) z‖ ≤ b ω) :
    ContDiffOn ℝ N (fun z => ∫ ω, Φ z ω ∂μ) U := by
  have hG1 := carleman_iteratedFDeriv_integral hU hs hm hb hbd
  have hint : ∀ j ≤ N, ∀ z ∈ U, Integrable (fun ω => iteratedFDeriv ℝ j (fun z => Φ z ω) z) μ :=
    fun j hj z hz => hb.mono' (hm j hj z hz) (Eventually.of_forall fun ω => hbd j hj z hz ω)
  set L := fun j : ℕ => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
  have hdiff : ∀ j < N, ∀ ω, ∀ z ∈ U,
      HasFDerivAt (fun z => iteratedFDeriv ℝ j (fun z => Φ z ω) z)
        (L j (iteratedFDeriv ℝ (j + 1) (fun z => Φ z ω) z)) z := by
    intro j hj ω z hz
    have h1 := (hs ω).differentiableOn_iteratedFDerivWithin (m := j) (by exact_mod_cast hj)
      hU.uniqueDiffOn
    have h2 : DifferentiableOn ℝ (iteratedFDeriv ℝ j (fun z => Φ z ω)) U :=
      h1.congr fun y hy => (iteratedFDerivWithin_of_isOpen j hU hy).symm
    have h3 := (h2.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    rw [fderiv_iteratedFDeriv] at h3
    exact h3
  have hG : ∀ j < N, ∀ z ∈ U, HasFDerivAt (fun z => ∫ ω, iteratedFDeriv ℝ j (fun z => Φ z ω) z ∂μ)
      (∫ ω, L j (iteratedFDeriv ℝ (j + 1) (fun z => Φ z ω) z) ∂μ) z := by
    intro j hj z hz
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := b) (hU.mem_nhds hz)
      (eventually_of_mem (hU.mem_nhds hz) fun z' hz' => hm j hj.le z' hz') (hint j hj.le z hz) ?_
      (Eventually.of_forall fun ω z' hz' => ?_) hb (Eventually.of_forall fun ω z' hz' =>
        hdiff j hj ω z' hz')
    · exact (LinearIsometryEquiv.continuous (L j)).comp_aestronglyMeasurable (hm (j + 1) hj z hz)
    · rw [LinearIsometryEquiv.norm_map]
      exact hbd (j + 1) hj z' hz' ω
  have heq : ∀ j ≤ N, EqOn (fun x => iteratedFDerivWithin ℝ j (fun z => ∫ ω, Φ z ω ∂μ) U x)
      (fun z => ∫ ω, iteratedFDeriv ℝ j (fun z => Φ z ω) z ∂μ) U := fun j hj x hx => by
    simp only
    rw [iteratedFDerivWithin_of_isOpen j hU hx, hG1 j hj x hx]
  refine contDiffOn_of_continuousOn_differentiableOn (fun j hj => ?_) (fun j hj => ?_)
  · have hj' : j ≤ N := by exact_mod_cast hj
    refine ContinuousOn.congr ?_ (heq j hj')
    refine continuousOn_of_dominated (bound := b) (fun z hz => hm j hj' z hz)
      (fun z hz => Eventually.of_forall fun ω => hbd j hj' z hz ω) hb
      (Eventually.of_forall fun ω => ?_)
    have h1 := (hs ω).continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast hj')
      hU.uniqueDiffOn
    exact h1.congr fun y hy => (iteratedFDerivWithin_of_isOpen j hU hy).symm
  · have hj' : j < N := by exact_mod_cast hj
    refine DifferentiableOn.congr ?_ (heq j hj'.le)
    exact fun z hz => (hG j hj' z hz).differentiableAt.differentiableWithinAt

end Integral

/-- Shift of `v′` under translation of velocities. -/
private theorem carleman_postV_shift (v q σ : Vel) : postV v (v + q) σ = v + postV 0 q σ := by
  have h1 : ‖v - (v + q)‖ = ‖q‖ := by rw [sub_add_cancel_left, norm_neg]
  have h2 : ‖(0 : Vel) - q‖ = ‖q‖ := by rw [zero_sub, norm_neg]
  simp only [postV, h1, h2]
  module

/-- Shift of `w′` under translation of velocities. -/
private theorem carleman_postW_shift (v q σ : Vel) : postW v (v + q) σ = v + postW 0 q σ := by
  have h1 : ‖v - (v + q)‖ = ‖q‖ := by rw [sub_add_cancel_left, norm_neg]
  have h2 : ‖(0 : Vel) - q‖ = ‖q‖ := by rw [zero_sub, norm_neg]
  simp only [postW, h1, h2]
  module

/-- The collision integral is invariant under translation of the first velocity. -/
private theorem carleman_integral_shift (v : Vel) (F : CollisionSpace → ℝ) :
    ∫ p, F p ∂collisionMeasure = ∫ p, F (v + p.1, p.2) ∂collisionMeasure := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.addLeft v)
        (MeasurableEquiv.refl (Metric.sphere (0 : Vel) 1))) collisionMeasure collisionMeasure := by
    unfold collisionMeasure
    exact (measurePreserving_add_left volume v).prod (MeasurePreserving.id _)
  exact (hmp.integral_comp' F).symm

/-- The integrand of the truncation in relative variables. -/
def carlemanTPhi (g : Gas) (k : ℕ) (t : ℝ) (z : Vel × Vel) (p : CollisionSpace) : ℝ :=
  carlemanCut k p.1 * (g t (z + (0, postV 0 p.1 p.2.val)).1 (z + (0, postV 0 p.1 p.2.val)).2 *
    g t (z + (0, postW 0 p.1 p.2.val)).1 (z + (0, postW 0 p.1 p.2.val)).2)

/-- The truncation in relative velocity variables. -/
private theorem carlemanTrunc_rel (g : Gas) (k : ℕ) (t : ℝ) (z : Vel × Vel) :
    carlemanTrunc g k t z = ∫ p, carlemanTPhi g k t z p ∂collisionMeasure := by
  unfold carlemanTrunc
  rw [carleman_integral_shift z.2]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [carlemanTPhi, gainTerm_kappa, carleman_postV_shift, carleman_postW_shift,
    add_sub_cancel_left, Prod.fst_add, Prod.snd_add, add_zero]

/-- Domination of the derivatives of the truncation integrand on bounded sets. -/
private theorem carleman_tphi_dom {S : ℝ} (hS : S < 1) (R : ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : Gas) (t M : ℝ), t ∈ Icc 0 S → jetNorm g t ≤ ENNReal.ofReal M → 0 ≤ M →
      ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2) →
      ∀ z : Vel × Vel, ‖z‖ ≤ R → ∀ p : CollisionSpace, ∀ j ≤ 8,
        ‖iteratedFDeriv ℝ j (fun z => carlemanTPhi g k t z p) z‖ ≤
          (Metric.closedBall (0 : Vel) (2 * ((k : ℝ) + 1)) ×ˢ (univ : Set (Metric.sphere (0 : Vel) 1))).indicator
            (fun _ => C * M ^ 2) p := by
  set R' := max R 0 + 2 * ((k : ℝ) + 1)
  obtain ⟨CB, hCB⟩ := (isCompact_closedBall (0 : Vel) R').exists_bound_of_continuousOn
    B_continuous.continuousOn
  obtain ⟨CD, hCD⟩ := (isCompact_closedBall (0 : Vel) R').exists_bound_of_continuousOn
    D_continuous.continuousOn
  obtain ⟨CH, hCH0, hCH⟩ := H_le
  set Wm := CH * max CB 0 + 1
  set Dm := 2 * max CD 1 + 1
  refine ⟨Wm * Wm * (Dm + Dm) ^ 8, by positivity, ?_⟩
  intro g t M ht hM hM0 hc z hz p j hj
  have hτ : |τ t| ≤ 1 := by rw [abs_le]; unfold τ; constructor <;> linarith [ht.1, ht.2]
  have hσ : ‖(p.2 : Vel)‖ = 1 := by simp
  by_cases hp : ‖p.1‖ ≤ 2 * ((k : ℝ) + 1)
  · rw [indicator_of_mem (show p ∈ Metric.closedBall (0 : Vel) (2 * ((k : ℝ) + 1)) ×ˢ univ from
      ⟨mem_closedBall_zero_iff.mpr hp, mem_univ _⟩)]
    set G := fun z : Vel × Vel => g t z.1 z.2
    have hpt : ∀ w : Vel × Vel, ‖w.2‖ ≤ R' → Wstar t w.1 w.2 ≤ Wm ∧ 2 * D w.2 + 1 ≤ Dm := by
      intro w hw
      have hb : w.2 ∈ Metric.closedBall (0 : Vel) R' := mem_closedBall_zero_iff.mpr hw
      constructor
      · have hB := hCB _ hb
        rw [Real.norm_eq_abs] at hB
        have h2 : B w.2 ≤ max CB 0 := ((le_abs_self _).trans hB).trans (le_max_left _ _)
        have h1 : H t w.1 w.2 ≤ CH * max CB 0 :=
          (hCH t w.1 w.2).trans (mul_le_mul_of_nonneg_left h2 hCH0.le)
        exact add_le_add h1 (Pstar_le_one _)
      · have := hCD _ hb
        rw [Real.norm_eq_abs] at this
        have := (le_abs_self _).trans this
        have := le_max_left CD 1
        linarith
    have hnorm : ∀ a : Vel, ‖a‖ ≤ ‖p.1‖ → ‖(z + (0, a)).2‖ ≤ R' := by
      intro a ha
      rw [Prod.snd_add]
      refine (norm_add_le _ _).trans ?_
      have := (norm_snd_le z).trans hz
      have := le_max_left R 0
      linarith
    have hjet : ∀ a : Vel, ‖a‖ ≤ ‖p.1‖ →
        carlemanJet (fun z => G (z + (0, a))) z (M * Wm) Dm := by
      intro a ha i hi
      rw [iteratedFDeriv_comp_add_right]
      obtain ⟨hW, hD⟩ := hpt (z + (0, a)) (hnorm a ha)
      refine ((carleman_slow_jet hM hM0 hτ (z + (0, a))) i hi).trans ?_
      have h1 := one_le_D (z + (0, a)).2
      gcongr
    have ha := carleman_postV_near 0 p.1 p.2 hσ
    have hb := carleman_postW_near 0 p.1 p.2 hσ
    simp only [sub_zero] at ha hb
    have hGa : ContDiff ℝ 8 (fun z => G (z + (0, postV 0 p.1 p.2.val))) :=
      hc.comp (contDiff_id.add contDiff_const)
    have hGb : ContDiff ℝ 8 (fun z => G (z + (0, postW 0 p.1 p.2.val))) :=
      hc.comp (contDiff_id.add contDiff_const)
    have hprod := (hjet _ ha).mul hGa hGb (by positivity) (by positivity) (hjet _ hb)
    have hcut := hprod.const_mul (hGa.mul hGb) (carlemanCut k p.1)
    have hcut1 : |carlemanCut k p.1| ≤ 1 := by
      unfold carlemanCut
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    refine (hcut j hj).trans ?_
    have hDm : 1 ≤ Dm + Dm := by
      have := le_max_right CD 1
      linarith
    calc |carlemanCut k p.1| * (M * Wm * (M * Wm)) * (Dm + Dm) ^ j
        ≤ 1 * (M * Wm * (M * Wm)) * (Dm + Dm) ^ 8 := by
          gcongr
      _ = Wm * Wm * (Dm + Dm) ^ 8 * M ^ 2 := by ring
  · rw [indicator_of_notMem (fun h : p ∈ Metric.closedBall (0 : Vel) (2 * ((k : ℝ) + 1)) ×ˢ
      (univ : Set (Metric.sphere (0 : Vel) 1)) => hp (mem_closedBall_zero_iff.mp h.1))]
    have h0 : (fun z => carlemanTPhi g k t z p) = fun _ => 0 := by
      funext z
      unfold carlemanTPhi carlemanCut
      rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have : 2 ≤ ‖p.1‖ / ((k : ℝ) + 1) := by
        rw [le_div_iff₀ hk]; push Not at hp; linarith
      linarith
    rw [h0]
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · simp
    · rw [iteratedFDeriv_const_of_ne hjp.ne']; simp

/-- Smoothness of the relative-variable integrand. -/
private theorem carlemanTPhi_contDiff {g : Gas} {t : ℝ} (hc : ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2))
    (k : ℕ) (p : CollisionSpace) : ContDiff ℝ 8 (fun z => carlemanTPhi g k t z p) := by
  unfold carlemanTPhi
  exact contDiff_const.mul ((hc.comp (contDiff_id.add contDiff_const)).mul
    (hc.comp (contDiff_id.add contDiff_const)))

/-- Continuity of the relative-variable integrand. -/
private theorem carlemanTPhi_continuous {g : Gas} {t : ℝ}
    (hc : ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2)) (k : ℕ) (z : Vel × Vel) :
    Continuous (fun p => carlemanTPhi g k t z p) := by
  have hG := hc.continuous
  have h0 := carleman_post_continuous 0
  unfold carlemanTPhi carlemanCut
  refine (Real.smoothTransition.continuous.comp (continuous_const.sub
    (continuous_fst.norm.div_const _))).mul ((hG.comp ?_).mul (hG.comp ?_))
  · exact continuous_const.add (continuous_const.prodMk h0.fst)
  · exact continuous_const.add (continuous_const.prodMk h0.snd)

/-- Smoothness and bounds of the truncation on a ball. -/
theorem carlemanTrunc_props {S : ℝ} (hS : S < 1) (R : ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : Gas) (t M : ℝ), t ∈ Icc 0 S → jetNorm g t ≤ ENNReal.ofReal M → 0 ≤ M →
      ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2) →
      ContDiffOn ℝ 8 (carlemanTrunc g k t) (Metric.ball 0 R) ∧
        ∀ z ∈ Metric.ball (0 : Vel × Vel) R, ∀ j ≤ 8,
          ‖iteratedFDeriv ℝ j (carlemanTrunc g k t) z‖ ≤ C * M ^ 2 := by
  obtain ⟨C0, hC0, hdom⟩ := carleman_tphi_dom hS R k
  set s : Set CollisionSpace :=
    Metric.closedBall (0 : Vel) (2 * ((k : ℝ) + 1)) ×ˢ (univ : Set (Metric.sphere (0 : Vel) 1))
  have hs : MeasurableSet s := measurableSet_closedBall.prod MeasurableSet.univ
  have hμ : collisionMeasure s ≠ ⊤ := by
    change ((volume : Measure Vel).prod scattering) s ≠ ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne (measure_ne_top _ _)
  refine ⟨C0 * (collisionMeasure s).toReal, by positivity, ?_⟩
  intro g t M ht hM hM0 hc
  have hU : IsOpen (Metric.ball (0 : Vel × Vel) R) := Metric.isOpen_ball
  have hfun : carlemanTrunc g k t = fun z => ∫ p, carlemanTPhi g k t z p ∂collisionMeasure :=
    funext fun z => carlemanTrunc_rel g k t z
  have hsm : ∀ ω, ContDiffOn ℝ (8 : ℕ) (fun z => carlemanTPhi g k t z ω) (Metric.ball 0 R) :=
    fun ω => (carlemanTPhi_contDiff hc k ω).contDiffOn
  have hmeas : ∀ j ≤ 8, ∀ z ∈ Metric.ball (0 : Vel × Vel) R, AEStronglyMeasurable
      (fun ω => iteratedFDeriv ℝ j (fun z => carlemanTPhi g k t z ω) z) collisionMeasure :=
    fun j hj z hz => (carleman_sm_iteratedFDeriv hU hsm (fun z _ =>
      (carlemanTPhi_continuous hc k z).stronglyMeasurable) j hj z hz).aestronglyMeasurable
  have hb : Integrable (s.indicator (fun _ => C0 * M ^ 2)) collisionMeasure :=
    (integrableOn_const (C := C0 * M ^ 2) hμ).integrable_indicator hs
  have hbd : ∀ j ≤ 8, ∀ z ∈ Metric.ball (0 : Vel × Vel) R, ∀ ω,
      ‖iteratedFDeriv ℝ j (fun z => carlemanTPhi g k t z ω) z‖ ≤
        s.indicator (fun _ => C0 * M ^ 2) ω := fun j hj z hz ω =>
    hdom g t M ht hM hM0 hc z (le_of_lt (mem_ball_zero_iff.mp hz)) ω j hj
  rw [hfun]
  refine ⟨carleman_contDiffOn_integral hU hsm hmeas hb hbd, fun z hz j hj => ?_⟩
  rw [carleman_iteratedFDeriv_integral hU hsm hmeas hb hbd j hj z hz]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hb
    (ae_of_all _ fun ω => hbd j hj z hz ω)).trans (le_of_eq ?_)
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, measureReal_def]
  ring

/-- Each truncation is `C^8` in the phase point. -/
theorem carlemanTrunc_contDiff {S : ℝ} (hS : S < 1) {g : Gas} {t M : ℝ} (ht : t ∈ Icc 0 S)
    (hM : jetNorm g t ≤ ENNReal.ofReal M) (hM0 : 0 ≤ M)
    (hc : ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2)) (k : ℕ) :
    ContDiff ℝ 8 (carlemanTrunc g k t) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  obtain ⟨C, -, h⟩ := carlemanTrunc_props hS (‖z‖ + 1) k
  exact ((h g t M ht hM hM0 hc).1).contDiffAt (Metric.isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr (by linarith)))

end BoltzmannBlowup.Torus
