module

public import BoltzmannBlowup.Torus.Regularity.Family
public import BoltzmannBlowup.Torus.Regularity.Input
public import BoltzmannBlowup.Torus.Conservation.SlabMapContinuity

/-!
# Phase regularity of the density (3.1)

For `t < 1` the density is written with the velocity shifted along the
position, `ρ_g(t,x) = ∫ g(t, x, w - x/τ) dw`. In the moving frame
`y = x + τ v` the integrand is `F(τ w, w - x/τ)` with `F = movingFrame g t`,
so position derivatives of `ρ_g` are velocity derivatives of `F` at fixed
`y`, i.e. pure `Z` derivatives (`eq:density`). These are bounded by the jet
norm times `W_* ≤ W`, whose velocity tails are uniformly small on `[0,S]`
(`density_tail`). Truncating the integral at `|w| ≤ n` and passing to the
limit (`collReg_limit_regular`) shows that `(t,x,v) ↦ ρ_g(t,x)` is phase regular
(`collReg_loss_regular`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

/-! ### Linear maps of the construction -/

/-- The shear `(x,v) ↦ (v,0)`. -/
def collRegShear : (Vel × Vel) →L[ℝ] (Vel × Vel) :=
  (ContinuousLinearMap.snd ℝ Vel Vel).prod 0

/-- The map `(x,v) ↦ (0,x)`. -/
def collRegLift : (Vel × Vel) →L[ℝ] (Vel × Vel) :=
  (0 : (Vel × Vel) →L[ℝ] Vel).prod (ContinuousLinearMap.fst ℝ Vel Vel)

/-- The linear part `(x,v) ↦ (0, -x/τ)` of the parametrisation of the density. -/
def collRegA (t : ℝ) : (Vel × Vel) →L[ℝ] (Vel × Vel) := (-(τ t)⁻¹) • collRegLift

/-- The translation part `w ↦ (τ w, w)` of the parametrisation of the density. -/
def collRegC (t : ℝ) (w : Vel) : Vel × Vel := (τ t • w, w)

/-- The integrand of the shifted density in the moving frame. -/
def collRegPhi (g : Gas) (t : ℝ) (z : Vel × Vel) (w : Vel) : ℝ :=
  movingFrame g t (collRegA t z + collRegC t w)

private theorem collRegA_apply (t : ℝ) (z : Vel × Vel) : collRegA t z = (0, -(τ t)⁻¹ • z.1) := by
  simp only [collRegA, collRegLift, smul_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', Prod.smul_mk]
  simp

private theorem tau_pos {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 0 < τ t := by
  unfold τ; linarith [ht.2]

private theorem collRegA_continuousOn : ContinuousOn collRegA (Ico 0 1) := by
  have : ContinuousOn (fun t : ℝ => -(τ t)⁻¹) (Ico 0 1) :=
    ((show Continuous τ by unfold τ; fun_prop).continuousOn.inv₀
      fun t ht => (tau_pos ht).ne').neg
  exact this.smul continuousOn_const

private theorem collRegLift_norm_le : ‖collRegLift‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  have : ‖collRegLift z‖ = ‖z.1‖ := by simp [collRegLift, Prod.norm_def]
  rw [this, one_mul]
  exact norm_fst_le z

private theorem collRegA_norm_le {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : ‖collRegA t‖ ≤ (τ t)⁻¹ := by
  unfold collRegA
  refine (norm_smul_le (-(τ t)⁻¹) collRegLift).trans ?_
  rw [norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (tau_pos ht).le)]
  calc (τ t)⁻¹ * ‖collRegLift‖ ≤ (τ t)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left collRegLift_norm_le (inv_nonneg.mpr (tau_pos ht).le)
    _ = _ := mul_one _

/-- The integrand is the density with the velocity shifted along the position. -/
theorem collRegPhi_eq (g : Gas) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (z : Vel × Vel) (w : Vel) :
    collRegPhi g t z w = g t z.1 (w - (τ t)⁻¹ • z.1) := by
  have hτ := (tau_pos ht).ne'
  simp only [collRegPhi, movingFrame, collRegA_apply, collRegC, Prod.fst_add, Prod.snd_add, zero_add]
  congr 1
  · simp only [smul_add, smul_neg, neg_smul, smul_smul, mul_inv_cancel₀ hτ, one_smul]
    abel
  · rw [neg_smul]; abel

/-! ### The moving frame of a phase-regular density -/

/-- The moving frame of a phase-regular density is a phase-regular family. -/
theorem collReg_moving_regular {g : Gas} (hg : PhaseRegular g) : FamilyRegular 8 (movingFrame g) := by
  have hc : Continuous (fun t => ContinuousLinearMap.id ℝ (Vel × Vel) + (-τ t) • collRegShear) :=
    continuous_const.add ((show Continuous τ by unfold τ; fun_prop).neg.smul continuous_const)
  refine (frame_family_regular hg _ hc).congr fun t _ => ?_
  funext w
  simp [movingFrame, collRegShear, sub_eq_add_neg]

private theorem collRegPhi_comp (g : Gas) (t : ℝ) (w : Vel) :
    (fun z => collRegPhi g t z w) = (fun y => movingFrame g t (y + collRegC t w)) ∘ collRegA t := rfl

/-- The derivatives of the integrand are derivatives of the moving frame
in velocity directions only. -/
theorem collReg_phi_iteratedFDeriv {g : Gas} (hg : PhaseRegular g) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    {j : ℕ} (hj : j ≤ 8) (z : Vel × Vel) (w : Vel) :
    iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z =
      (iteratedFDeriv ℝ j (movingFrame g t) (collRegA t z + collRegC t w)).compContinuousLinearMap
        (fun _ => collRegA t) := by
  have hM := (collReg_moving_regular hg).1 t ht
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (8 : ℕ) := by exact_mod_cast hj
  have hc : ContDiff ℝ (8 : ℕ) (fun y => movingFrame g t (y + collRegC t w)) :=
    hM.comp (contDiff_id.add contDiff_const)
  rw [collRegPhi_comp, (collRegA t).iteratedFDeriv_comp_right hc z hj']
  rw [iteratedFDeriv_comp_add_right]

/-- The integrand is smooth in phase. -/
theorem collReg_phi_contDiff {g : Gas} (hg : PhaseRegular g) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (w : Vel) : ContDiff ℝ ((8 : ℕ) : WithTop ℕ∞) (fun z => collRegPhi g t z w) := by
  rw [collRegPhi_comp]
  exact ((collReg_moving_regular hg).1 t ht).comp (contDiff_id.add contDiff_const) |>.comp
    (collRegA t).contDiff

/-- The derivatives of the integrand are jointly continuous. -/
theorem collReg_phi_continuousOn {g : Gas} (hg : PhaseRegular g) {j : ℕ} (hj : j ≤ 8) :
    ContinuousOn (fun q : ℝ × (Vel × Vel) × Vel =>
      iteratedFDeriv ℝ j (fun z => collRegPhi g q.1 z q.2.2) q.2.1) (Ico 0 1 ×ˢ univ ×ˢ univ) := by
  have hM := collReg_moving_regular hg
  have hA : ContinuousOn (fun q : ℝ × (Vel × Vel) × Vel => collRegA q.1) (Ico 0 1 ×ˢ univ ×ˢ univ) :=
    collRegA_continuousOn.comp continuousOn_fst fun q hq => hq.1
  have hp : ContinuousOn (fun q : ℝ × (Vel × Vel) × Vel => collRegA q.1 q.2.1 + collRegC q.1 q.2.2)
      (Ico 0 1 ×ˢ univ ×ˢ univ) := by
    refine (hA.clm_apply continuousOn_snd.fst).add ?_
    unfold collRegC
    exact (Continuous.continuousOn (by unfold τ; fun_prop))
  have h1 : ContinuousOn (fun q : ℝ × (Vel × Vel) × Vel =>
      iteratedFDeriv ℝ j (movingFrame g q.1) (collRegA q.1 q.2.1 + collRegC q.1 q.2.2))
      (Ico 0 1 ×ˢ univ ×ˢ univ) :=
    (hM.2 j hj).comp (f := fun q : ℝ × (Vel × Vel) × Vel =>
      (q.1, collRegA q.1 q.2.1 + collRegC q.1 q.2.2)) (continuousOn_fst.prodMk hp)
      fun q hq => ⟨hq.1, mem_univ _⟩
  have h2 : ContinuousOn (fun q : ℝ × (Vel × Vel) × Vel =>
      ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin j => Vel × Vel) (fun _ : Fin j => Vel × Vel) ℝ (fun _ => collRegA q.1))
      (Ico 0 1 ×ˢ univ ×ˢ univ) :=
    (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin j => Vel × Vel) (fun _ : Fin j => Vel × Vel) ℝ).cont.comp_continuousOn
      (continuousOn_pi.mpr fun _ => hA)
  refine (h2.clm_apply h1).congr fun q hq => ?_
  exact collReg_phi_iteratedFDeriv hg hq.1 hj q.2.1 q.2.2

/-! ### Bounds from the jet norm -/

private theorem collReg_jet_le {h : Gas} {t : ℝ} (hfin : jetNorm h t ≠ ⊤) {j : ℕ} (hj : j ≤ 8)
    (w : Vel × Vel) :
    ‖(iteratedFDeriv ℝ j (movingFrame h t) w).compContinuousLinearMap
        (fun _ => frameScale (D w.2)⁻¹)‖ ≤ (jetNorm h t).toReal * Wstar t (w.1 - τ t • w.2) w.2 := by
  have hle : ENNReal.ofReal (‖(iteratedFDeriv ℝ j (movingFrame h t) w).compContinuousLinearMap
      (fun _ => frameScale (D w.2)⁻¹)‖ / Wstar t (w.1 - τ t • w.2) w.2) ≤ jetNorm h t :=
    le_iSup₂_of_le (f := fun (j : Fin 9) (w : Vel × Vel) => ENNReal.ofReal
      (‖(iteratedFDeriv ℝ j (movingFrame h t) w).compContinuousLinearMap
        (fun _ => frameScale (D w.2)⁻¹)‖ / Wstar t (w.1 - τ t • w.2) w.2))
      (⟨j, by omega⟩ : Fin 9) w le_rfl
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  rwa [div_le_iff₀ (Wstar_pos _ _ _)] at h2

private theorem one_le_bracket_collReg (v : Vel) : 1 ≤ bracket v := by
  unfold bracket
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖v‖])

private theorem norm_le_bracket_collReg (v : Vel) : ‖v‖ ≤ bracket v := by
  have := Real.abs_le_sqrt (x := ‖v‖) (y := 1 + ‖v‖ ^ 2) (by linarith)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- The weight `W_*` is at most `W`. -/
theorem collReg_Wstar_le_W (t : ℝ) (x v : Vel) : Wstar t x v ≤ W t x v := by
  unfold Wstar W Pstar P
  have : bracket v ^ (-(13 / 3 : ℝ)) ≤ bracket v ^ (-(3 + δ)) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_bracket_collReg v) (by norm_num [δ])
  linarith

/-- Pointwise bound of the derivatives of the integrand by the jet norm. -/
private theorem collReg_phi_bound {g : Gas} (hg : PhaseRegular g) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hfin : jetNorm g t ≠ ⊤) {j : ℕ} (hj : j ≤ 8) (z : Vel × Vel) (w : Vel) :
    ‖iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z‖ ≤
      (jetNorm g t).toReal * W t z.1 (w - (τ t)⁻¹ • z.1) * (τ t)⁻¹ ^ j := by
  rw [collReg_phi_iteratedFDeriv hg ht hj]
  set p := collRegA t z + collRegC t w with hp
  set A := iteratedFDeriv ℝ j (movingFrame g t) p
  set S := frameScale (D p.2)⁻¹
  have hSA : S.comp (collRegA t) = collRegA t := by
    refine ContinuousLinearMap.ext fun u => ?_
    simp [S, frameScale, collRegA_apply]
  have hsplit : A.compContinuousLinearMap (fun _ => collRegA t) =
      (A.compContinuousLinearMap (fun _ => S)).compContinuousLinearMap (fun _ => collRegA t) := by
    ext m; simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; funext i
    rw [← ContinuousLinearMap.comp_apply S (collRegA t), hSA]
  have hp1 : p.1 - τ t • p.2 = z.1 := by
    have hτ := (tau_pos ht).ne'
    simp only [hp, collRegA_apply, collRegC, Prod.fst_add, Prod.snd_add, zero_add]
    simp only [smul_add, smul_neg, neg_smul, smul_smul, mul_inv_cancel₀ hτ, one_smul]
    abel
  have hp2 : p.2 = w - (τ t)⁻¹ • z.1 := by
    simp only [hp, collRegA_apply, collRegC, Prod.snd_add]; rw [neg_smul]; abel
  have hJ := ENNReal.toReal_nonneg (a := jetNorm g t)
  rw [hsplit]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 := collReg_jet_le hfin hj p
  rw [hp1] at h1
  have h2 : ‖collRegA t‖ ^ j ≤ (τ t)⁻¹ ^ j :=
    pow_le_pow_left₀ (norm_nonneg _) (collRegA_norm_le ht) j
  have h3 : (jetNorm g t).toReal * Wstar t z.1 p.2 ≤ (jetNorm g t).toReal * W t z.1 p.2 :=
    mul_le_mul_of_nonneg_left (collReg_Wstar_le_W _ _ _) hJ
  rw [← hp2]
  exact mul_le_mul (h1.trans h3) h2 (by positivity)
    (mul_nonneg hJ (W_pos _ _ _).le)

/-! ### Tails and the limit -/

private theorem collReg_tail {C : ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ (x : Vel) (r : ℝ),
      0 < r → ∫⁻ w, fastPart t x r w ≤ ENNReal.ofReal (C * K t * r ^ (-δ)))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x a : Vel) {n : ℝ} (hn : ‖a‖ < n) :
    ∫⁻ w in (Metric.closedBall (0 : Vel) n)ᶜ, ENNReal.ofReal (W t x (w - a)) ≤
      ENNReal.ofReal (C * K t * (n - ‖a‖) ^ (-δ)) := by
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
  calc ∫⁻ w in (Metric.closedBall (0 : Vel) n)ᶜ, ENNReal.ofReal (W t x (w - a))
      ≤ ∫⁻ w in (Metric.closedBall (0 : Vel) n)ᶜ, fastPart t x (n - ‖a‖) (w - a) := by
        refine setLIntegral_mono' measurableSet_closedBall.compl fun w hw => ?_
        have hw' : n < ‖w‖ := by simpa using hw
        have hb : n - ‖a‖ ≤ bracket (w - a) := by
          have h1 := norm_le_bracket_collReg (w - a)
          have h2 : ‖w‖ - ‖a‖ ≤ ‖w - a‖ := norm_sub_norm_le w a
          linarith
        unfold fastPart
        rw [indicator_of_mem (show w - a ∈ {u : Vel | n - ‖a‖ ≤ bracket u} from hb)]
    _ ≤ ∫⁻ w, fastPart t x (n - ‖a‖) (w - a) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ w, fastPart t x (n - ‖a‖) w := lintegral_sub_right_eq_self _ a
    _ ≤ _ := hC t ht2 ht.2.ne x _ (by linarith)

private theorem K_le_collReg {S t : ℝ} (hS : S < 1) (ht : t ∈ Icc 0 S) :
    K t ≤ (1 - S) ^ (-(1 / 3 : ℝ)) := by
  unfold K
  have h1 : 1 - S ≤ |1 - t| := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by norm_num)

/-- `(3.1)`, qualitatively: the density `ρ_g(t,x)` (the loss frequency for the
constant kernel) of a phase-regular density with bounded jets is phase
regular as a function of `(t,x,v)`. -/
theorem collReg_loss_regular {g : Gas} (hg : PhaseRegular g)
    (hjet : ∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M) :
    FamilyRegular 8 (fun t (z : Vel × Vel) => loss κ g t z.1 z.2) := by
  obtain ⟨C, hC0, hC⟩ := density_tail
  have hfin : ∀ t ∈ Ico (0 : ℝ) 1, jetNorm g t ≠ ⊤ := fun t ht => by
    obtain ⟨M, hM⟩ := hjet t ht.2
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM t ⟨ht.1, le_rfl⟩)
  have hmeas : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j ≤ 8, ∀ z : Vel × Vel,
      Continuous (fun w => iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z) := fun t ht j hj z =>
    (collReg_phi_continuousOn hg hj).comp_continuous (f := fun w : Vel => (t, z, w)) (by fun_prop)
      fun w => ⟨ht, mem_univ _, mem_univ _⟩
  have hWint : ∀ t ∈ Ico (0 : ℝ) 1, ∀ (x a : Vel), Integrable (fun w => W t x (w - a)) :=
    fun t ht x a => (W_slice_integrable ⟨ht.1, by linarith [ht.2]⟩ ht.2.ne x).comp_sub_right a
  have hint : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j ≤ 8, ∀ z : Vel × Vel,
      Integrable (fun w => iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z) := by
    intro t ht j hj z
    refine Integrable.mono' (((hWint t ht z.1 ((τ t)⁻¹ • z.1)).const_mul
      ((jetNorm g t).toReal)).mul_const ((τ t)⁻¹ ^ j)) (hmeas t ht j hj z).aestronglyMeasurable
      (Eventually.of_forall fun w => collReg_phi_bound hg ht (hfin t ht) hj z w)
  have hint0 : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z : Vel × Vel, Integrable (fun w => collRegPhi g t z w) := by
    intro t ht z
    have hc : Continuous (fun w => collRegPhi g t z w) :=
      ((collReg_moving_regular hg).1 t ht).continuous.comp
        (continuous_const.add (by unfold collRegC; fun_prop))
    refine Integrable.mono' (((hWint t ht z.1 ((τ t)⁻¹ • z.1)).const_mul
      ((jetNorm g t).toReal)).mul_const ((τ t)⁻¹ ^ 0)) hc.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    have := collReg_phi_bound hg ht (hfin t ht) (j := 0) (by norm_num) z w
    rwa [norm_iteratedFDeriv_zero] at this
  have hcomp := fun n : ℕ => collReg_compact_integral (μ := (volume : Measure Vel)) (Φ := collRegPhi g)
    (K := Metric.closedBall (0 : Vel) n) (N := 8) (isCompact_closedBall _ _)
    measurableSet_closedBall measure_closedBall_lt_top.ne (fun s hs ω _ => collReg_phi_contDiff hg hs ω)
    (fun j hj => (collReg_phi_continuousOn hg hj).mono
      (prod_mono subset_rfl (prod_mono subset_rfl (subset_univ _))))
  have hreg := collReg_limit_regular (E := Vel × Vel) (N := 8)
    (fun n t z => ∫ w in Metric.closedBall (0 : Vel) n, collRegPhi g t z w)
    (fun t z => ∫ w, collRegPhi g t z w)
    (fun t z j => ∫ w, iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z)
    (fun n => (hcomp n).1) ?_ ?_
  · refine hreg.1.congr fun t ht => funext fun z => ?_
    show ∫ w, collRegPhi g t z w = loss κ g t z.1 z.2
    rw [loss_kappa]
    simp_rw [collRegPhi_eq g ht]
    exact integral_sub_right_eq_self (fun w => g t z.1 w) _
  · intro S hS r j hj ε hε
    obtain ⟨M, hM⟩ := hjet S hS
    have hS1 : 0 < 1 - S := by linarith
    set M' := max M 0
    set r' := (1 - S)⁻¹ * max r 0
    set KS := (1 - S) ^ (-(1 / 3 : ℝ))
    set B := M' * (1 - S)⁻¹ ^ 8
    have hM' : 0 ≤ M' := le_max_right _ _
    have hKS : 0 ≤ KS := by positivity
    have hB : 0 ≤ B := by positivity
    have hr' : 0 ≤ r' := by positivity
    have hlim0 : Tendsto (fun n : ℕ => B * (C * KS * ((n : ℝ) + -r') ^ (-δ))) atTop
        (𝓝 (B * (C * KS * 0))) :=
      ((tendsto_rpow_neg_atTop (by norm_num [δ] : (0 : ℝ) < δ)).comp
        (tendsto_atTop_add_const_right _ (-r') tendsto_natCast_atTop_atTop)).const_mul _
        |>.const_mul _
    rw [mul_zero, mul_zero] at hlim0
    have hev := (hlim0.eventually (gt_mem_nhds hε)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (r' + 1)))
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
    refine ⟨n₀, fun n hn t ht z hz => ?_⟩
    obtain ⟨hnε, hnr⟩ := hn₀ n hn
    have htI : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have hτ := tau_pos htI
    have hτS : 1 - S ≤ τ t := by unfold τ; linarith [ht.2]
    have hτinv : (τ t)⁻¹ ≤ (1 - S)⁻¹ := inv_anti₀ hS1 hτS
    have hτ1 : 1 ≤ (τ t)⁻¹ := one_le_inv₀ hτ |>.mpr (by unfold τ; linarith [ht.1])
    show ‖iteratedFDeriv ℝ j (fun z => ∫ w in Metric.closedBall (0 : Vel) n, collRegPhi g t z w) z -
      ∫ w, iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z‖ ≤ ε
    rw [(hcomp n).2 t htI j hj z, ← integral_add_compl (s := Metric.closedBall (0 : Vel) n)
      measurableSet_closedBall (hint t htI j hj z), sub_add_cancel_left, norm_neg]
    set a := (τ t)⁻¹ • z.1
    have ha : ‖a‖ ≤ r' := by
      simp only [a, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
      exact mul_le_mul hτinv ((norm_fst_le z).trans (hz.trans (le_max_left _ _)))
        (norm_nonneg _) (by positivity)
    have hJ : (jetNorm g t).toReal ≤ M' :=
      ENNReal.toReal_le_of_le_ofReal hM' ((hM t ht).trans (ENNReal.ofReal_le_ofReal
        (le_max_left _ _)))
    have hpt : ∀ w, ‖iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z‖ₑ ≤
        ENNReal.ofReal B * ENNReal.ofReal (W t z.1 (w - a)) := by
      intro w
      rw [← ENNReal.ofReal_mul hB, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((collReg_phi_bound hg htI (hfin t htI) hj z w).trans ?_)
      have hpow : (τ t)⁻¹ ^ j ≤ (1 - S)⁻¹ ^ 8 :=
        (pow_le_pow_right₀ hτ1 hj).trans (pow_le_pow_left₀ (by positivity) hτinv 8)
      have hW := (W_pos t z.1 (w - a)).le
      calc (jetNorm g t).toReal * W t z.1 (w - a) * (τ t)⁻¹ ^ j
          ≤ M' * W t z.1 (w - a) * (1 - S)⁻¹ ^ 8 := by gcongr
        _ = B * W t z.1 (w - a) := by ring
    have hna : ‖a‖ < (n : ℝ) := by linarith
    have hfinal : ‖∫ w in (Metric.closedBall (0 : Vel) n)ᶜ,
        iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z‖ₑ ≤ ENNReal.ofReal ε := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine (setLIntegral_mono' measurableSet_closedBall.compl fun w _ => hpt w).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl (collReg_tail hC htI z.1 a hna)).trans ?_
      rw [← ENNReal.ofReal_mul hB]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hnε.le)
      have h1 : ((n : ℝ) - ‖a‖) ^ (-δ) ≤ ((n : ℝ) + -r') ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num [δ])
      have h2 := K_le_collReg hS ht
      have hK0 : 0 ≤ K t := by unfold K; positivity
      gcongr
    rw [← ofReal_norm] at hfinal
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hfinal
  · intro t ht z
    have h := tendsto_setIntegral_of_monotone (μ := volume)
      (s := fun n : ℕ => Metric.closedBall (0 : Vel) n) (fun _ => measurableSet_closedBall)
      (fun m n hmn => Metric.closedBall_subset_closedBall (by exact_mod_cast hmn))
      (hint0 t ht z).integrableOn
    rwa [Metric.iUnion_closedBall_nat, Measure.restrict_univ] at h

end BoltzmannBlowup.Torus
